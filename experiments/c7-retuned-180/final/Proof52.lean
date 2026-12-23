import Geometry52
namespace Iter52
theorem seed_check : seedsOK = true := by native_decide
theorem local_laws : lawsOK = true := by native_decide
theorem row_check : geometryOK = true := by native_decide
theorem calculation : run = (51,1000000000001485782052353431863672614940421779068338755144521) := by native_decide
end Iter52
namespace Iter52
theorem schedule_check : scheduleOK = true := by native_decide
theorem excess : scale < run.2 := by
  rw [calculation]
  decide
end Iter52
