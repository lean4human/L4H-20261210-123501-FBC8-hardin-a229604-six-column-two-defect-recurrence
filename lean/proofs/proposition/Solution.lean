-- trureturing-ref: 1161e97e2525bf5f234321685d4420c8c52f30a4
import Target
import D5.S3.StatisticalMechanics.Potts.SquareStripDefects.HardinA229604Strip

open D5.S3.StatisticalMechanics.Potts.StripDefects
open D5.S3.StatisticalMechanics.Potts.SquareStripDefects

private theorem hardinA229604_tail_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (r : HardinA229604Row q k) (rows : List (HardinA229604Row q k)) :
    hardinA229604TailDefects H V r rows = DefectTransfer.tailDefects H V r rows := by
  induction rows generalizing r with
  | nil => rfl
  | cons s rows ih =>
    simp only [hardinA229604TailDefects, DefectTransfer.tailDefects, ih] <;> rfl

private theorem hardinA229604_defects_eq {q k : ℕ} (H V : Finset (Fin k × Fin k))
    (rows : List (HardinA229604Row q k)) :
    hardinA229604Defects H V rows = DefectTransfer.defects H V rows := by
  cases rows with
  | nil => rfl
  | cons r rows =>
    simp only [hardinA229604Defects, DefectTransfer.defects, hardinA229604_tail_eq] <;> rfl

private theorem hardinA229604_count_eq (n : ℕ) :
    hardinA229604Count n = HardinA229604Strip.a n := by
  unfold hardinA229604Count HardinA229604Strip.a
  apply congrArg Finset.card
  apply Finset.ext
  intro f
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, hardinA229604_defects_eq] <;> rfl

theorem wishpool_solution : wishpool_target_prop := by
  intro t
  simpa only [hardinA229604_count_eq] using HardinA229604Strip.result t
