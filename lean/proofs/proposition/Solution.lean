-- trureturing-ref: b89bb4cfce96ac716857dc8d6ff588befbf65ffd
import Target
import D5.S3.Combinatorics.EdgeLabeling.DDMOGSevenNodeThreeCycles

open D5.S3.Combinatorics.EdgeLabeling
open DDMOGThreeNodeOrnaments

theorem wishpool_solution : wishpool_target_prop := by
  have upstream := DDMOGSevenNodeThreeCycles.threeCycles_sevenNode_minimum
  constructor
  · obtain ⟨G, g, hG, hg, h, hh⟩ := upstream.2
    exact ⟨by decide, Fin 8, inferInstance, G, g, hG, hg, h, hh⟩
  · rintro L ⟨hL, V, _, G, g, hG, hg, h, hh⟩
    let : NeZero L := ⟨by omega⟩
    exact ((upstream.1 G g hG hg).2 L ⟨hL, h, hh⟩).2
