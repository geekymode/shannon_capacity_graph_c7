import Geometry52
namespace Iter52
theorem seed_check : seedsOK = true := by native_decide
theorem local_laws : lawsOK = true := by native_decide
theorem row_check : geometryOK = true := by native_decide
theorem calculation : run = (52,1000000001074654522571694401130406228579938474318775919788669) := by native_decide
end Iter52
namespace Iter52
theorem schedule_check : scheduleOK = true := by native_decide
theorem excess : scale < run.2 := by
  rw [calculation]
  decide
end Iter52
