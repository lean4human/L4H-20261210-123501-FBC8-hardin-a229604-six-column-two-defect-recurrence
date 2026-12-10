import Mathlib

abbrev HardinA229604Row (q k : ℕ) := Fin k → Fin q

def hardinA229604BondDefects {q k : ℕ} (edges : Finset (Fin k × Fin k))
    (r s : HardinA229604Row q k) : ℕ :=
  (edges.filter fun e => r e.1 = s e.2).card

def hardinA229604TailDefects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    HardinA229604Row q k → List (HardinA229604Row q k) → ℕ
  | _, [] => 0
  | r, s :: rows =>
    hardinA229604BondDefects V r s + hardinA229604BondDefects H s s +
      hardinA229604TailDefects H V s rows

def hardinA229604Defects {q k : ℕ} (H V : Finset (Fin k × Fin k)) :
    List (HardinA229604Row q k) → ℕ
  | [] => 0
  | r :: rows => hardinA229604BondDefects H r r + hardinA229604TailDefects H V r rows

/-- The five bonds within a row. -/
def hardinA229604Horizontal : Finset (Fin 6 × Fin 6) :=
  Finset.univ.image fun j : Fin 5 => (j.castSucc, j.succ)

/-- Between successive rows, bonds join corresponding columns. -/
def hardinA229604Vertical : Finset (Fin 6 × Fin 6) :=
  (Finset.univ : Finset (Fin 6)).diag

/-- Each smaller colour has already appeared in the cell order. -/
def hardinA229604Canonical {C : Type*} [LT C] {k : ℕ} (f : C → Fin k) : Prop :=
  ∀ i b, b < f i → ∃ j, j < i ∧ f j = b

/-- Literal count of normalized arrays in row-major order. -/
def hardinA229604Count (n : ℕ) : ℕ :=
  letI : DecidablePred (fun f : Fin n × Fin 6 → Fin 3 =>
    @hardinA229604Canonical (Fin n × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f) :=
    fun _ => by unfold hardinA229604Canonical; infer_instance
  (Finset.univ.filter fun f : Fin n × Fin 6 → Fin 3 =>
    hardinA229604Defects hardinA229604Horizontal hardinA229604Vertical
      (List.ofFn fun i j => f (i, j)) = 2 ∧
    (@hardinA229604Canonical (Fin n × Fin 6)
      (LinearOrder.lift' finProdFinEquiv finProdFinEquiv.injective).toLT 3 f)).card

/-- The recurrence for every strip height of at least 24. -/
def wishpool_target_prop : Prop :=
  ∀ t : ℕ, (hardinA229604Count (t + 24) : ℤ) =
    90 * (hardinA229604Count (t + 23) : ℤ)
    - 3573 * (hardinA229604Count (t + 22) : ℤ)
    + 83214 * (hardinA229604Count (t + 21) : ℤ)
    - 1278486 * (hardinA229604Count (t + 20) : ℤ)
    + 13836015 * (hardinA229604Count (t + 19) : ℤ)
    - 110021385 * (hardinA229604Count (t + 18) : ℤ)
    + 661896144 * (hardinA229604Count (t + 17) : ℤ)
    - 3076398702 * (hardinA229604Count (t + 16) : ℤ)
    + 11214272853 * (hardinA229604Count (t + 15) : ℤ)
    - 32398609896 * (hardinA229604Count (t + 14) : ℤ)
    + 74677395474 * (hardinA229604Count (t + 13) : ℤ)
    - 137758028106 * (hardinA229604Count (t + 12) : ℤ)
    + 203308881255 * (hardinA229604Count (t + 11) : ℤ)
    - 239066083215 * (hardinA229604Count (t + 10) : ℤ)
    + 222060410955 * (hardinA229604Count (t + 9) : ℤ)
    - 160604595216 * (hardinA229604Count (t + 8) : ℤ)
    + 88409012652 * (hardinA229604Count (t + 7) : ℤ)
    - 35729023024 * (hardinA229604Count (t + 6) : ℤ)
    + 9979813584 * (hardinA229604Count (t + 5) : ℤ)
    - 1718948736 * (hardinA229604Count (t + 4) : ℤ)
    + 137388096 * (hardinA229604Count (t + 3) : ℤ)
