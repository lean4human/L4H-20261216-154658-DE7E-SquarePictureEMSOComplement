import Target
import PictureSeparation

open OMAProof.MSOPictures (upper1 separatesUpper1)

theorem wishpool_solution : wishpool_target_prop := by
  classical
  refine ⟨2, by decide, complementWitness, fun q => ?_⟩
  obtain ⟨n, hn, P, hP⟩ := separatesUpper1 (toSigma q)
  refine ⟨n, hn, P, fun h => hP ?_⟩
  have he : ¬ holds37448 P complementWitness Fin.elim0 ↔ upper1.Holds P :=
    (not_congr (complementWitness_correct hn P)).trans Classical.not_not
  exact he.symm.trans (h.symm.trans (toSigma_correct P q).symm)
