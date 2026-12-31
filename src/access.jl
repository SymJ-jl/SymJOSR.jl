# The structure of an expression: what kind of node it is, and its parts. The rest of
# the package looks at expressions through these, not through the fields of SymJ's nodes
# (`kind`, `args`, `exps`, `num`, `coefs`, `name`), so this file is the one that knows how
# SymJ stores them. (ruleindex.jl also reads SymJ's compiled patterns.)
#
#   kind        test       parts
#   number      isnum      numval(u)
#   symbol      issym
#   sum         issum      constterm(u) + Σ c*t for (t, c) in termpairs(u)
#   product     isprod     coef(u) * Π b^e for (b, e) in factorpairs(u)
#   power       ispow      powbase(u)^powexp(u); base_exp(u) is the pair
#   function    isfn       fnname(u)(fnargs(u)...); fnarg(u) for one argument
#
# x^2 is a power, 3x^2 a product; sqrt(x) is x^(1/2), exp(x) is E^x and 1/x is x^-1, all
# powers, and a/b is the product a * b^-1. `_terms` and `_factors` (sums.jl) give a sum's
# terms and a product's factors as expressions, the number included.

# ---- what u is

isnum(u::Sym) = u.kind == SymJ.NUMBER
issym(u::Sym) = u.kind == SymJ.SYMBOL
issum(u::Sym) = u.kind == SymJ.ADD
isprod(u::Sym) = u.kind == SymJ.MUL
ispow(u::Sym) = u.kind == SymJ.POW
isfn(u::Sym) = u.kind == SymJ.FN
# ... of the name given, or of one of the names (a collection, or the keys of a Dict)
isfn(u::Sym, names) = isfn(u) && _named(u.name, names)
# ... and of one argument
isfn1(u::Sym) = isfn(u) && length(u.args) == 1
isfn1(u::Sym, names) = isfn1(u) && _named(u.name, names)
_named(n::Symbol, name::Symbol) = n === name
_named(n::Symbol, names::AbstractDict) = haskey(names, n)
_named(n::Symbol, names) = n in names

# a number, a symbol, a parameter or a constant (π, e)
isleaf(u::Sym) = !(issum(u) || isprod(u) || ispow(u) || isfn(u))
# without parts: a leaf, or a function of no arguments
isatom(u::Sym) = isempty(u.args)

# ---- the parts of a node of one kind

numval(u::Sym) = u.num                       # a number's value

powbase(u::Sym) = u.args[1]
powexp(u::Sym) = u.args[2]
# any u as a power: (base, exponent), the exponent 1 when u is not one
base_exp(u::Sym) = ispow(u) ? (powbase(u), powexp(u)) : (u, SymJ.ONE)

fnname(u::Sym) = u.name
fnargs(u::Sym) = u.args
fnarg(u::Sym) = u.args[1]                    # the argument of a function of one

coef(u::Sym) = u.num                         # a product's number (1 when it has none)
bases(u::Sym) = u.args                       # its other factors: bases, and
exps(u::Sym) = u.exps                        #   the exponent of each (none in other nodes)
factorpairs(u::Sym) = zip(u.args, u.exps)    # (base, exponent) of each
# any u as a product: a vector of the (base, exponent) pairs, without the number of a
# product
allfactorpairs(u::Sym) = isprod(u) ? collect(factorpairs(u)) : [base_exp(u)]

constterm(u::Sym) = u.num                    # a sum's number (0 when it has none)
termpairs(u::Sym) = zip(u.args, u.coefs)     # (term, coefficient) of each other term
termcoefs(u::Sym) = u.coefs

# ---- the parts of any node: a sum's terms without their coefficients, a product's bases
# and exponents, a power's base and exponent, a function's arguments

subexprs(u::Sym) = u.args                    # (a product's exponents left out)
anychild(f, u::Sym) = any(f, u.args) || any(f, u.exps)
allchild(f, u::Sym) = all(f, u.args) && all(f, u.exps)
eachchild(f, u::Sym) = (foreach(f, u.args); foreach(f, u.exps))

# the number a node of any kind carries: numval, coef or constterm
nodenum(u::Sym) = u.num

# u with f applied to its parts (a sum's terms and a product's factors whole), and u
# itself when none changes
mapparts(f, u::Sym) = SymJ._rw_parts(f, u)
