# Where the rules come from: OSRIntegrationBase's, by default its osr-rules-condensed
# artifact (the rule files of one OpenSymbolicRules Integration commit, which Pkg downloads
# with the package), else a directory (`use_rules_dir!`, ENV["OSR_RULES_DIR"]) or a download
# of a branch, tag or commit (`update_rules!`). The test problems are not in the artifact:
# `upstream_dir` is a whole Integration tree for the rules in use.
import OSRIntegrationBase

const rules_dir = OSRIntegrationBase.rules_dir
const use_rules_dir! = OSRIntegrationBase.use_rules_dir!
const update_rules! = OSRIntegrationBase.update_rules!
const rules_version = OSRIntegrationBase.rules_version
const upstream_dir = OSRIntegrationBase.upstream_dir

# SYMJOSR_INTEGRATION_DIR, this package's name for OSR_RULES_DIR before the rules moved to
# OSRIntegrationBase, still works
function _rules_init()
    OSRIntegrationBase.on_rules_change(() -> empty!(_RULESETS))
    d = get(ENV, "SYMJOSR_INTEGRATION_DIR", "")
    isempty(d) || haskey(ENV, "OSR_RULES_DIR") || (ENV["OSR_RULES_DIR"] = d)
    nothing
end
