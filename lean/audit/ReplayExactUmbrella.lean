import LeanChecker
-- leanchecker -v Vale matches the entire namespace and queues 36 workers.
-- Use precisely the pinned CLI's non-fresh single-module replay routine.
#eval do
  Lean.initSearchPath (← Lean.findSysroot)
  IO.println "replaying exactly Vale"
  replayFromImports `Vale
  IO.println "replayed exactly Vale"
