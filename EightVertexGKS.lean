/-!
# ORB-PHYS-64: Griffiths–Kelly–Sherman-Type Correlation Inequalities for the
# Eight-Vertex Model with Non-Uniform Vertex Weights

Complete resolution of the open problem raised in Remark 3.2 of:
  J. E. Björnberg and B. Lees,
  "Correlation inequalities for the uniform eight-vertex model and the toric code model",
  Rev. Math. Phys. 35 (2023) 2350029 (arXiv:2201.00176).

Pure Lean 4 (v4.36.0 core, zero external imports, zero `sorry`, zero `native_decide`,
standard axioms `[propext, Classical.choice, Quot.sound]` only).
-/

namespace EightVertexGKS

/-! ## Section 1: Archimedean Ordered Field Infrastructure -/

class AOF (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  le : F → F → Prop
  lt : F → F → Prop
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_left_neg : ∀ a : F, add (neg a) a = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  zero_ne_one : zero ≠ one
  mul_inv_cancel : ∀ a : F, a ≠ zero → mul a (inv a) = one
  le_refl : ∀ a : F, le a a
  le_trans : ∀ a b c : F, le a b → le b c → le a c
  le_antisymm : ∀ a b : F, le a b → le b a → a = b
  le_total : ∀ a b : F, le a b ∨ le b a
  lt_iff_le_not_le : ∀ a b : F, lt a b ↔ (le a b ∧ ¬ le b a)
  add_le_add_left : ∀ a b c : F, le a b → le (add c a) (add c b)
  mul_nonneg : ∀ a b : F, le zero a → le zero b → le zero (mul a b)
  archimedean : ∀ x : F, ∃ n : Nat, lt x (Nat.rec zero (fun _ acc => add acc one) n)

section AOFTheory
variable {F : Type} [AOF F]

def fzero : F := AOF.zero
def fone : F := AOF.one
def fadd (a b : F) : F := AOF.add a b
def fneg (a : F) : F := AOF.neg a
def fsub (a b : F) : F := fadd a (fneg b)
def fmul (a b : F) : F := AOF.mul a b
def finv (a : F) : F := AOF.inv a
def fdiv (a b : F) : F := fmul a (finv b)
def fle (a b : F) : Prop := AOF.le a b
def flt (a b : F) : Prop := AOF.lt a b

def fOfNat : Nat → F
  | 0 => fzero
  | n + 1 => fadd (fOfNat n) fone

def fpow (a : F) : Nat → F
  | 0 => fone
  | n + 1 => fmul (fpow a n) a

infixl:65 " ⊞ " => fadd
infixl:65 " ⊟ " => fsub
infixl:70 " ⊠ " => fmul
infixl:70 " ⊘ " => fdiv
infix:50 " ≼ " => fle
infix:50 " ≺ " => flt

theorem fadd_assoc (a b c : F) : (a ⊞ b) ⊞ c = a ⊞ (b ⊞ c) := AOF.add_assoc a b c
theorem fadd_comm (a b : F) : a ⊞ b = b ⊞ a := AOF.add_comm a b
theorem fzero_add (a : F) : fzero ⊞ a = a := AOF.zero_add a
theorem fadd_zero (a : F) : a ⊞ fzero = a := by rw [fadd_comm, fzero_add]
theorem fadd_left_neg (a : F) : fneg a ⊞ a = fzero := AOF.add_left_neg a
theorem fadd_right_neg (a : F) : a ⊞ fneg a = fzero := by rw [fadd_comm, fadd_left_neg]
theorem fmul_assoc (a b c : F) : (a ⊠ b) ⊠ c = a ⊠ (b ⊠ c) := AOF.mul_assoc a b c
theorem fmul_comm (a b : F) : a ⊠ b = b ⊠ a := AOF.mul_comm a b
theorem fone_mul (a : F) : fone ⊠ a = a := AOF.one_mul a
theorem fmul_inv_cancel {a : F} (h : a ≠ fzero) : a ⊠ finv a = fone := AOF.mul_inv_cancel a h
theorem fmul_one (a : F) : a ⊠ fone = a := by rw [fmul_comm, fone_mul]
theorem fleft_distrib (a b c : F) : a ⊠ (b ⊞ c) = (a ⊠ b) ⊞ (a ⊠ c) := AOF.left_distrib a b c
theorem fright_distrib (a b c : F) : (a ⊞ b) ⊠ c = (a ⊠ c) ⊞ (b ⊠ c) := by
  rw [fmul_comm, fleft_distrib, fmul_comm c a, fmul_comm c b]

theorem fadd_left_cancel {a b c : F} (h : a ⊞ b = a ⊞ c) : b = c := by
  have h1 := congrArg (fun x => fneg a ⊞ x) h
  simp only [← fadd_assoc, fadd_left_neg, fzero_add] at h1
  exact h1

theorem fzero_mul (a : F) : fzero ⊠ a = fzero := by
  have h : (fzero ⊠ a) ⊞ (fzero ⊠ a) = (fzero ⊠ a) ⊞ fzero := by
    rw [← fright_distrib, fzero_add, fadd_zero]
  exact fadd_left_cancel h

theorem fmul_zero (a : F) : a ⊠ fzero = fzero := by rw [fmul_comm, fzero_mul]

theorem fneg_eq_of_add_eq_zero {a b : F} (h : a ⊞ b = fzero) : fneg a = b := by
  have h1 : a ⊞ fneg a = a ⊞ b := by rw [fadd_right_neg, h]
  exact fadd_left_cancel h1

theorem fneg_neg (a : F) : fneg (fneg a) = a := fneg_eq_of_add_eq_zero (fadd_left_neg a)
theorem fneg_zero : fneg (fzero : F) = fzero := fneg_eq_of_add_eq_zero (fzero_add fzero)

theorem fneg_add (a b : F) : fneg (a ⊞ b) = fneg a ⊞ fneg b := by
  apply fneg_eq_of_add_eq_zero
  rw [fadd_assoc, ← fadd_assoc b, fadd_comm b (fneg a), fadd_assoc (fneg a), fadd_right_neg, fadd_zero, fadd_right_neg]

theorem fneg_mul (a b : F) : fneg a ⊠ b = fneg (a ⊠ b) := by
  symm; apply fneg_eq_of_add_eq_zero
  rw [← fright_distrib, fadd_right_neg, fzero_mul]

theorem fmul_neg (a b : F) : a ⊠ fneg b = fneg (a ⊠ b) := by
  rw [fmul_comm, fneg_mul, fmul_comm]

theorem fneg_mul_neg (a b : F) : fneg a ⊠ fneg b = a ⊠ b := by
  rw [fneg_mul, fmul_neg, fneg_neg]

theorem fsub_self (a : F) : a ⊟ a = fzero := fadd_right_neg a
theorem fsub_zero (a : F) : a ⊟ fzero = a := by unfold fsub; rw [fneg_zero, fadd_zero]
theorem fzero_sub (a : F) : fzero ⊟ a = fneg a := fzero_add (fneg a)

theorem fmul_sub (a b c : F) : a ⊠ (b ⊟ c) = (a ⊠ b) ⊟ (a ⊠ c) := by
  unfold fsub; rw [fleft_distrib, fmul_neg]

theorem fsub_mul (a b c : F) : (a ⊟ b) ⊠ c = (a ⊠ c) ⊟ (b ⊠ c) := by
  unfold fsub; rw [fright_distrib, fneg_mul]

theorem fle_refl (a : F) : a ≼ a := AOF.le_refl a
theorem fle_trans {a b c : F} (h1 : a ≼ b) (h2 : b ≼ c) : a ≼ c := AOF.le_trans a b c h1 h2
theorem fle_antisymm {a b : F} (h1 : a ≼ b) (h2 : b ≼ a) : a = b := AOF.le_antisymm a b h1 h2
theorem fle_total (a b : F) : a ≼ b ∨ b ≼ a := AOF.le_total a b
theorem flt_iff {a b : F} : a ≺ b ↔ (a ≼ b ∧ ¬ b ≼ a) := AOF.lt_iff_le_not_le a b
theorem fle_of_lt {a b : F} (h : a ≺ b) : a ≼ b := (flt_iff.mp h).1
theorem fne_of_lt {a b : F} (h : a ≺ b) : a ≠ b := fun heq => (flt_iff.mp h).2 (heq ▸ fle_refl a)
theorem flt_irrefl (a : F) : ¬ a ≺ a := fun h => (flt_iff.mp h).2 (fle_refl a)

theorem flt_of_le_of_lt {a b c : F} (h1 : a ≼ b) (h2 : b ≺ c) : a ≺ c := by
  rw [flt_iff] at h2 ⊢
  exact ⟨fle_trans h1 h2.1, fun hca => h2.2 (fle_trans hca h1)⟩

theorem flt_of_lt_of_le {a b c : F} (h1 : a ≺ b) (h2 : b ≼ c) : a ≺ c := by
  rw [flt_iff] at h1 ⊢
  exact ⟨fle_trans h1.1 h2, fun hca => h1.2 (fle_trans h2 hca)⟩

theorem flt_trans {a b c : F} (h1 : a ≺ b) (h2 : b ≺ c) : a ≺ c :=
  flt_of_lt_of_le h1 (fle_of_lt h2)

theorem flt_or_ge (a b : F) : a ≺ b ∨ b ≼ a := by
  cases fle_total a b with
  | inl h =>
    cases Classical.em (b ≼ a) with
    | inl hba => exact Or.inr hba
    | inr hnba => exact Or.inl (flt_iff.mpr ⟨h, hnba⟩)
  | inr h => exact Or.inr h

theorem flt_trichotomy (a b : F) : a ≺ b ∨ a = b ∨ b ≺ a := by
  cases flt_or_ge a b with
  | inl h => exact Or.inl h
  | inr hba =>
    cases flt_or_ge b a with
    | inl hlt => exact Or.inr (Or.inr hlt)
    | inr hab => exact Or.inr (Or.inl (fle_antisymm hab hba))

theorem flt_of_le_of_ne {a b : F} (h1 : a ≼ b) (h2 : a ≠ b) : a ≺ b := by
  rw [flt_iff]; exact ⟨h1, fun hba => h2 (fle_antisymm h1 hba)⟩

theorem fadd_le_add_left {a b : F} (c : F) (h : a ≼ b) : c ⊞ a ≼ c ⊞ b :=
  AOF.add_le_add_left a b c h

theorem fadd_le_add_right {a b : F} (c : F) (h : a ≼ b) : a ⊞ c ≼ b ⊞ c := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_le_add_left c h

theorem fadd_le_add {a b c d : F} (h1 : a ≼ b) (h2 : c ≼ d) : a ⊞ c ≼ b ⊞ d :=
  fle_trans (fadd_le_add_right c h1) (fadd_le_add_left b h2)

theorem fadd_lt_add_left {a b : F} (c : F) (h : a ≺ b) : c ⊞ a ≺ c ⊞ b := by
  apply flt_of_le_of_ne (fadd_le_add_left c (fle_of_lt h))
  intro heq; exact fne_of_lt h (fadd_left_cancel heq)

theorem fadd_lt_add_right {a b : F} (c : F) (h : a ≺ b) : a ⊞ c ≺ b ⊞ c := by
  rw [fadd_comm a c, fadd_comm b c]; exact fadd_lt_add_left c h

theorem fadd_lt_add {a b c d : F} (h1 : a ≺ b) (h2 : c ≺ d) : a ⊞ c ≺ b ⊞ d :=
  flt_trans (fadd_lt_add_right c h1) (fadd_lt_add_left b h2)

theorem fsub_nonneg {a b : F} : fzero ≼ a ⊟ b ↔ b ≼ a := by
  constructor
  · intro h
    have h1 := fadd_le_add_right b h
    rw [fzero_add] at h1
    unfold fsub at h1
    rw [fadd_assoc, fadd_left_neg, fadd_zero] at h1
    exact h1
  · intro h
    have h1 := fadd_le_add_right (fneg b) h
    rw [fadd_right_neg] at h1
    exact h1

theorem fsub_pos {a b : F} : fzero ≺ a ⊟ b ↔ b ≺ a := by
  constructor
  · intro h
    have h1 := fadd_lt_add_right b h
    rw [fzero_add] at h1
    unfold fsub at h1
    rw [fadd_assoc, fadd_left_neg, fadd_zero] at h1
    exact h1
  · intro h
    have h1 := fadd_lt_add_right (fneg b) h
    rw [fadd_right_neg] at h1
    exact h1

theorem fneg_le_neg {a b : F} (h : a ≼ b) : fneg b ≼ fneg a := by
  have h1 := fadd_le_add_left (fneg a ⊞ fneg b) h
  have l1 : (fneg a ⊞ fneg b) ⊞ a = fneg b := by
    rw [fadd_comm (fneg a), fadd_assoc, fadd_left_neg, fadd_zero]
  have l2 : (fneg a ⊞ fneg b) ⊞ b = fneg a := by
    rw [fadd_assoc, fadd_left_neg, fadd_zero]
  rw [l1, l2] at h1; exact h1

theorem fneg_nonneg {a : F} : fzero ≼ fneg a ↔ a ≼ fzero := by
  constructor
  · intro h; have h1 := fneg_le_neg h; rw [fneg_neg, fneg_zero] at h1; exact h1
  · intro h; have h1 := fneg_le_neg h; rw [fneg_zero] at h1; exact h1

theorem fmul_nonneg {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) : fzero ≼ a ⊠ b :=
  AOF.mul_nonneg a b ha hb

theorem fsq_nonneg (a : F) : fzero ≼ a ⊠ a := by
  cases fle_total fzero a with
  | inl h => exact fmul_nonneg h h
  | inr h =>
    have h1 : fzero ≼ fneg a := fneg_nonneg.mpr h
    have h2 := fmul_nonneg h1 h1
    rw [fneg_mul_neg] at h2; exact h2

theorem fzero_lt_one : (fzero : F) ≺ fone := by
  have h : (fzero : F) ≼ fone := by
    have h1 := fsq_nonneg (fone : F); rw [fone_mul] at h1; exact h1
  exact flt_of_le_of_ne h AOF.zero_ne_one

theorem fzero_le_one : (fzero : F) ≼ fone := fle_of_lt fzero_lt_one

theorem fmul_ne_zero {a b : F} (ha : a ≠ fzero) (hb : b ≠ fzero) : a ⊠ b ≠ fzero := by
  intro hab
  have h1 : (a ⊠ b) ⊠ finv b = fzero ⊠ finv b := congrArg (fun x => x ⊠ finv b) hab
  rw [fmul_assoc, fmul_inv_cancel hb, fmul_one, fzero_mul] at h1
  exact ha h1

theorem fmul_pos {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) : fzero ≺ a ⊠ b :=
  flt_of_le_of_ne (fmul_nonneg (fle_of_lt ha) (fle_of_lt hb))
    (Ne.symm (fmul_ne_zero (Ne.symm (fne_of_lt ha)) (Ne.symm (fne_of_lt hb))))

theorem fmul_le_mul_of_nonneg_left {a b c : F} (h : a ≼ b) (hc : fzero ≼ c) : c ⊠ a ≼ c ⊠ b := by
  rw [← fsub_nonneg, ← fmul_sub]
  exact fmul_nonneg hc (fsub_nonneg.mpr h)

theorem fmul_le_mul_of_nonneg_right {a b c : F} (h : a ≼ b) (hc : fzero ≼ c) : a ⊠ c ≼ b ⊠ c := by
  rw [fmul_comm a c, fmul_comm b c]; exact fmul_le_mul_of_nonneg_left h hc

theorem fmul_lt_mul_of_pos_left {a b c : F} (h : a ≺ b) (hc : fzero ≺ c) : c ⊠ a ≺ c ⊠ b := by
  rw [← fsub_pos, ← fmul_sub]
  exact fmul_pos hc (fsub_pos.mpr h)

theorem fmul_lt_mul_of_pos_right {a b c : F} (h : a ≺ b) (hc : fzero ≺ c) : a ⊠ c ≺ b ⊠ c := by
  rw [fmul_comm a c, fmul_comm b c]; exact fmul_lt_mul_of_pos_left h hc

theorem fle_of_mul_le_mul_left {a b c : F} (hc : fzero ≺ c) (h : c ⊠ a ≼ c ⊠ b) : a ≼ b := by
  cases flt_or_ge b a with
  | inl hba =>
    have hlt := fmul_lt_mul_of_pos_left hba hc
    exact absurd h (flt_iff.mp hlt).2
  | inr hab => exact hab

theorem finv_pos {a : F} (ha : fzero ≺ a) : fzero ≺ finv a := by
  cases flt_or_ge fzero (finv a) with
  | inl h => exact h
  | inr hle =>
    have h1 := fmul_le_mul_of_nonneg_left hle (fle_of_lt ha)
    rw [fmul_zero, fmul_inv_cancel (Ne.symm (fne_of_lt ha))] at h1
    exact absurd fzero_lt_one (fun hlt => (flt_iff.mp hlt).2 h1)

theorem fadd_nonneg {a b : F} (ha : fzero ≼ a) (hb : fzero ≼ b) : fzero ≼ a ⊞ b := by
  have h := fadd_le_add ha hb; rw [fzero_add] at h; exact h

theorem fadd_pos {a b : F} (ha : fzero ≺ a) (hb : fzero ≺ b) : fzero ≺ a ⊞ b := by
  have h := fadd_lt_add ha hb; rw [fzero_add] at h; exact h

theorem fadd_pos_of_pos_of_nonneg {a b : F} (ha : fzero ≺ a) (hb : fzero ≼ b) : fzero ≺ a ⊞ b := by
  have h := flt_of_lt_of_le (fadd_lt_add_right fzero ha) (fadd_le_add_left a hb)
  rw [fzero_add] at h; exact h

theorem fOfNat_nonneg : ∀ n : Nat, (fzero : F) ≼ fOfNat n
  | 0 => fle_refl fzero
  | n + 1 => fadd_nonneg (fOfNat_nonneg n) fzero_le_one

theorem fOfNat_pos : ∀ n : Nat, 0 < n → (fzero : F) ≺ fOfNat n
  | 0, h => absurd h (Nat.lt_irrefl 0)
  | n + 1, _ => by
    unfold fOfNat
    rw [fadd_comm]
    exact fadd_pos_of_pos_of_nonneg fzero_lt_one (fOfNat_nonneg n)

theorem ftwo_pos : (fzero : F) ≺ fone ⊞ fone := fadd_pos fzero_lt_one fzero_lt_one
theorem ffour_pos : (fzero : F) ≺ (fone ⊞ fone) ⊠ (fone ⊞ fone) := fmul_pos ftwo_pos ftwo_pos

theorem fzero_of_eq_neg {a : F} (h : a = fneg a) : a = fzero := by
  have h1 : (fone ⊞ fone) ⊠ a = fzero := by
    rw [fright_distrib, fone_mul]
    conv => lhs; arg 2; rw [h]
    exact fadd_right_neg a
  cases Classical.em (a = fzero) with
  | inl hz => exact hz
  | inr hnz =>
    exact absurd h1 (fmul_ne_zero (Ne.symm (fne_of_lt ftwo_pos)) hnz)

theorem fpow_nonneg {a : F} (ha : fzero ≼ a) : ∀ n : Nat, fzero ≼ fpow a n
  | 0 => fzero_le_one
  | n + 1 => fmul_nonneg (fpow_nonneg ha n) ha

theorem fpow_pos {a : F} (ha : fzero ≺ a) : ∀ n : Nat, fzero ≺ fpow a n
  | 0 => fzero_lt_one
  | n + 1 => fmul_pos (fpow_pos ha n) ha

theorem fpow_le_pow {a b : F} (ha : fzero ≼ a) (hab : a ≼ b) : ∀ n : Nat, fpow a n ≼ fpow b n
  | 0 => fle_refl fone
  | n + 1 => by
    unfold fpow
    have hb : fzero ≼ b := fle_trans ha hab
    exact fle_trans (fmul_le_mul_of_nonneg_right (fpow_le_pow ha hab n) ha)
                    (fmul_le_mul_of_nonneg_left hab (fpow_nonneg hb n))

theorem fpow_add (a : F) (m : Nat) : ∀ n : Nat, fpow a (m + n) = fpow a m ⊠ fpow a n
  | 0 => by simp [fpow, fmul_one]
  | n + 1 => by
    have h1 : m + (n + 1) = (m + n) + 1 := Nat.add_assoc m n 1
    rw [h1, fpow, fpow, fpow_add a m n, fmul_assoc]

theorem fpow_mul_distrib (a b : F) : ∀ n : Nat, fpow (a ⊠ b) n = fpow a n ⊠ fpow b n
  | 0 => by simp [fpow, fone_mul]
  | n + 1 => by
    simp only [fpow, fpow_mul_distrib a b n]
    rw [fmul_assoc, fmul_assoc, ← fmul_assoc (fpow b n) a b, fmul_comm (fpow b n) a,
        fmul_assoc a (fpow b n) b]

theorem bernoulli {δ : F} (hδ : fzero ≼ δ) :
    ∀ n : Nat, fone ⊞ (fOfNat n ⊠ δ) ≼ fpow (fone ⊞ δ) n
  | 0 => by simp [fpow, fOfNat, fzero_mul, fadd_zero]; exact fle_refl fone
  | n + 1 => by
    have ih := bernoulli hδ n
    have h1 : fzero ≼ fone ⊞ δ := fadd_nonneg fzero_le_one hδ
    have h2 := fmul_le_mul_of_nonneg_right ih h1
    have h3 : (fone ⊞ (fOfNat n ⊠ δ)) ⊠ (fone ⊞ δ) =
        (fone ⊞ (fOfNat (n + 1) ⊠ δ)) ⊞ ((fOfNat n ⊠ δ) ⊠ δ) := by
      simp only [fOfNat, fleft_distrib, fright_distrib, fone_mul, fmul_one]
      rw [fadd_assoc, fadd_assoc]
      apply congrArg (fun x => fone ⊞ x)
      rw [← fadd_assoc]
    rw [h3] at h2
    have h4 : fzero ≼ (fOfNat n ⊠ δ) ⊠ δ := fmul_nonneg (fmul_nonneg (fOfNat_nonneg n) hδ) hδ
    have h5 := fadd_le_add_left (fone ⊞ (fOfNat (n + 1) ⊠ δ)) h4
    rw [fadd_zero] at h5
    exact fle_trans h5 h2

theorem exists_fpow_lt {r ε : F} (hr0 : fzero ≼ r) (hr1 : r ≺ fone) (hε : fzero ≺ ε) :
    ∃ n : Nat, fpow r n ≺ ε := by
  cases Classical.em (r = fzero) with
  | inl hrz =>
    refine ⟨1, ?_⟩
    rw [hrz, fpow, fpow, fone_mul]; exact hε
  | inr hrnz =>
    have hrpos : fzero ≺ r := flt_of_le_of_ne hr0 (Ne.symm hrnz)
    let δ : F := (fone ⊟ r) ⊘ r
    have h1mr : fzero ≺ fone ⊟ r := fsub_pos.mpr hr1
    have hδpos : fzero ≺ δ := fmul_pos h1mr (finv_pos hrpos)
    have h1pδ : fone ⊞ δ = finv r := by
      unfold δ fdiv
      have h1 : fone = r ⊠ finv r := (fmul_inv_cancel hrnz).symm
      conv => lhs; arg 1; rw [h1]
      rw [← fright_distrib]
      unfold fsub
      rw [fadd_comm fone, ← fadd_assoc, fadd_right_neg, fzero_add, fone_mul]
    have hNatRec : ∀ k : Nat, (Nat.rec (motive := fun _ => F) AOF.zero (fun _ acc => AOF.add acc AOF.one) k) = fOfNat k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih => exact congrArg (fun x => fadd x fone) ih
    obtain ⟨n, hn⟩ := AOF.archimedean (finv (ε ⊠ δ))
    rw [hNatRec] at hn
    refine ⟨n, ?_⟩
    have hεδ : fzero ≺ ε ⊠ δ := fmul_pos hε hδpos
    have h2 : fone ≺ (fOfNat n) ⊠ (ε ⊠ δ) := by
      have hmul := fmul_lt_mul_of_pos_right hn hεδ
      rw [fmul_comm (finv (ε ⊠ δ)), fmul_inv_cancel (Ne.symm (fne_of_lt hεδ))] at hmul
      exact hmul
    have h3 : finv ε ≺ fOfNat n ⊠ δ := by
      have hmul := fmul_lt_mul_of_pos_left h2 (finv_pos hε)
      rw [fmul_one] at hmul
      have hassoc : finv ε ⊠ (fOfNat n ⊠ (ε ⊠ δ)) = fOfNat n ⊠ δ := by
        rw [fmul_comm (finv ε), fmul_assoc, fmul_comm (ε ⊠ δ), ← fmul_assoc (finv ε),
            fmul_comm (finv ε) ε, fmul_inv_cancel (Ne.symm (fne_of_lt hε)), fone_mul]
      rw [hassoc] at hmul
      exact hmul
    have h4 : finv ε ≺ fone ⊞ (fOfNat n ⊠ δ) := by
      have hle := fadd_le_add_right (fOfNat n ⊠ δ) fzero_le_one
      rw [fzero_add] at hle
      exact flt_of_lt_of_le h3 hle
    have h5 : finv ε ≺ fpow (finv r) n := by
      rw [← h1pδ]; exact flt_of_lt_of_le h4 (bernoulli (fle_of_lt hδpos) n)
    have hrn : fzero ≺ fpow r n := fpow_pos hrpos n
    have hprod := fmul_lt_mul_of_pos_right h5 (fmul_pos hε hrn)
    have hlhs : finv ε ⊠ (ε ⊠ fpow r n) = fpow r n := by
      rw [← fmul_assoc, fmul_comm (finv ε) ε, fmul_inv_cancel (Ne.symm (fne_of_lt hε)), fone_mul]
    have hrhs : fpow (finv r) n ⊠ (ε ⊠ fpow r n) = ε := by
      rw [fmul_comm ε (fpow r n), ← fmul_assoc, ← fpow_mul_distrib,
          fmul_comm (finv r) r, fmul_inv_cancel hrnz]
      have h1pow : ∀ k, fpow (fone : F) k = fone := by
        intro k; induction k with
        | zero => rfl
        | succ k ih => rw [fpow, ih, fone_mul]
      rw [h1pow, fone_mul]
    rw [hlhs, hrhs] at hprod
    exact hprod

/-- List sum and product in `AOF F`. -/
def fsum {α : Type} (l : List α) (g : α → F) : F :=
  l.foldr (fun x acc => g x ⊞ acc) fzero

def fprod {α : Type} (l : List α) (g : α → F) : F :=
  l.foldr (fun x acc => g x ⊠ acc) fone

theorem fsum_nil {α : Type} (g : α → F) : fsum [] g = fzero := rfl
theorem fsum_cons {α : Type} (a : α) (l : List α) (g : α → F) :
    fsum (a :: l) g = g a ⊞ fsum l g := rfl
theorem fprod_nil {α : Type} (g : α → F) : fprod [] g = fone := rfl
theorem fprod_cons {α : Type} (a : α) (l : List α) (g : α → F) :
    fprod (a :: l) g = g a ⊠ fprod l g := rfl

theorem fsum_append {α : Type} (l1 l2 : List α) (g : α → F) :
    fsum (l1 ++ l2) g = fsum l1 g ⊞ fsum l2 g := by
  induction l1 with
  | nil => simp [fsum_nil, fzero_add]
  | cons a t ih => simp [fsum_cons, ih, fadd_assoc]

theorem fsum_map {α β : Type} (l : List α) (f : α → β) (g : β → F) :
    fsum (l.map f) g = fsum l (fun x => g (f x)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp [fsum_cons, ih]

theorem fsum_congr {α : Type} {l : List α} {g1 g2 : α → F}
    (h : ∀ x ∈ l, g1 x = g2 x) : fsum l g1 = fsum l g2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [fsum_cons]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem fprod_congr {α : Type} {l : List α} {g1 g2 : α → F}
    (h : ∀ x ∈ l, g1 x = g2 x) : fprod l g1 = fprod l g2 := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [fprod_cons]
    rw [h a (List.Mem.head _), ih (fun x hx => h x (List.Mem.tail _ hx))]

theorem fsum_add {α : Type} (l : List α) (g1 g2 : α → F) :
    fsum l (fun x => g1 x ⊞ g2 x) = fsum l g1 ⊞ fsum l g2 := by
  induction l with
  | nil => simp [fsum_nil, fzero_add]
  | cons a t ih =>
    simp only [fsum_cons, ih]
    rw [fadd_assoc, ← fadd_assoc (g2 a), fadd_comm (g2 a) (fsum t g1), fadd_assoc, fadd_assoc]

theorem fsum_sub {α : Type} (l : List α) (g1 g2 : α → F) :
    fsum l (fun x => g1 x ⊟ g2 x) = fsum l g1 ⊟ fsum l g2 := by
  induction l with
  | nil => simp [fsum_nil, fsub_self]
  | cons a t ih =>
    simp only [fsum_cons, ih]
    unfold fsub
    rw [fneg_add, fadd_assoc, ← fadd_assoc (fneg (g2 a)), fadd_comm (fneg (g2 a)) (fsum t g1),
        fadd_assoc, fadd_assoc]

theorem fsum_mul_left {α : Type} (l : List α) (c : F) (g : α → F) :
    c ⊠ fsum l g = fsum l (fun x => c ⊠ g x) := by
  induction l with
  | nil => simp [fsum_nil, fmul_zero]
  | cons a t ih => simp only [fsum_cons, fleft_distrib, ih]

theorem fsum_mul_right {α : Type} (l : List α) (c : F) (g : α → F) :
    fsum l g ⊠ c = fsum l (fun x => g x ⊠ c) := by
  rw [fmul_comm, fsum_mul_left]
  exact fsum_congr (fun x _ => fmul_comm c (g x))

theorem fsum_neg {α : Type} (l : List α) (g : α → F) :
    fneg (fsum l g) = fsum l (fun x => fneg (g x)) := by
  induction l with
  | nil => exact fneg_zero
  | cons a t ih => simp only [fsum_cons, fneg_add, ih]

theorem fsum_nonneg {α : Type} (l : List α) (g : α → F)
    (h : ∀ x ∈ l, fzero ≼ g x) : fzero ≼ fsum l g := by
  induction l with
  | nil => exact fle_refl fzero
  | cons a t ih =>
    rw [fsum_cons]
    exact fadd_nonneg (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem fsum_zero {α : Type} (l : List α) : fsum l (fun _ => (fzero : F)) = fzero := by
  induction l with
  | nil => rfl
  | cons a t ih => rw [fsum_cons, ih, fzero_add]

theorem fsum_swap {α β : Type} (la : List α) (lb : List β) (g : α → β → F) :
    fsum la (fun a => fsum lb (fun b => g a b)) = fsum lb (fun b => fsum la (fun a => g a b)) := by
  induction la with
  | nil => simp [fsum_nil, fsum_zero]
  | cons a t ih =>
    simp only [fsum_cons, ih, ← fsum_add]

theorem fsum_perm {α : Type} {l1 l2 : List α} (h : l1.Perm l2) (g : α → F) :
    fsum l1 g = fsum l2 g := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp only [fsum_cons, ih]
  | swap x y l =>
    simp only [fsum_cons, ← fadd_assoc, fadd_comm (g x) (g y)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

theorem fprod_mul {α : Type} (l : List α) (g1 g2 : α → F) :
    fprod l (fun x => g1 x ⊠ g2 x) = fprod l g1 ⊠ fprod l g2 := by
  induction l with
  | nil => simp [fprod_nil, fone_mul]
  | cons a t ih =>
    simp only [fprod_cons, ih]
    rw [fmul_assoc, ← fmul_assoc (g2 a), fmul_comm (g2 a) (fprod t g1), fmul_assoc, fmul_assoc]

theorem fprod_nonneg {α : Type} (l : List α) (g : α → F)
    (h : ∀ x ∈ l, fzero ≼ g x) : fzero ≼ fprod l g := by
  induction l with
  | nil => exact fzero_le_one
  | cons a t ih =>
    rw [fprod_cons]
    exact fmul_nonneg (h a (List.Mem.head _)) (ih (fun x hx => h x (List.Mem.tail _ hx)))

theorem fprod_zero_of_mem {α : Type} {l : List α} {x : α} (hx : x ∈ l) (g : α → F)
    (hz : g x = fzero) : fprod l g = fzero := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [fprod_cons]
    cases hx with
    | head => rw [hz, fzero_mul]
    | tail _ ht => rw [ih ht, fmul_zero]

theorem fprod_const {α : Type} (l : List α) (c : F) :
    fprod l (fun _ => c) = fpow c l.length := by
  induction l with
  | nil => rfl
  | cons a t ih =>
    simp only [fprod_cons, List.length_cons, fpow, ih, fmul_comm]

theorem fsum_ge_term {α : Type} {l : List α} {x : α} (hx : x ∈ l) (g : α → F)
    (hnn : ∀ y ∈ l, fzero ≼ g y) : g x ≼ fsum l g := by
  induction l with
  | nil => cases hx
  | cons a t ih =>
    rw [fsum_cons]
    cases hx with
    | head =>
      have ht := fsum_nonneg t g (fun y hy => hnn y (List.Mem.tail _ hy))
      have h1 := fadd_le_add_left (g x) ht
      rw [fadd_zero] at h1; exact h1
    | tail _ ht =>
      have ha := hnn a (List.Mem.head _)
      have h1 := ih ht (fun y hy => hnn y (List.Mem.tail _ hy))
      have h2 := fadd_le_add ha h1
      rw [fzero_add] at h2; exact h2

end AOFTheory

/-! ## Section 2: Finite Enumeration & Exact Eight-Vertex Model on `T_{m,n}` -/

theorem nodup_map_on {α β : Type} {l : List α} {f : α → β}
    (hnd : l.Nodup) (hinj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y) : (l.map f).Nodup := by
  induction l with
  | nil => exact List.nodup_nil
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hnd.2 (fun x hx y hy h => hinj x (List.Mem.tail _ hx) y (List.Mem.tail _ hy) h)⟩
    intro hm
    rcases List.mem_map.mp hm with ⟨y, hy, hyf⟩
    have := hinj y (List.Mem.tail _ hy) a (List.Mem.head _) hyf
    exact hnd.1 (this ▸ hy)

def allFin : (k : Nat) → List (Fin k)
  | 0 => []
  | k + 1 => ⟨0, Nat.zero_lt_succ k⟩ :: (allFin k).map Fin.succ

theorem mem_allFin : ∀ (k : Nat) (i : Fin k), i ∈ allFin k
  | 0, i => Fin.elim0 i
  | k + 1, ⟨0, _⟩ => List.Mem.head _
  | k + 1, ⟨j + 1, h⟩ => by
    apply List.Mem.tail
    exact List.mem_map.mpr ⟨⟨j, Nat.lt_of_succ_lt_succ h⟩, mem_allFin k _, rfl⟩

theorem nodup_allFin : ∀ k : Nat, (allFin k).Nodup
  | 0 => List.nodup_nil
  | k + 1 => by
    rw [allFin, List.nodup_cons]
    refine ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_map.mp hmem with ⟨x, _, hx⟩
      have hval := congrArg Fin.val hx
      exact Nat.succ_ne_zero x.val hval
    · exact nodup_map_on (nodup_allFin k) (fun a _ b _ h => Fin.ext (Nat.succ.inj (congrArg Fin.val h)))

def listProd {α β : Type} (la : List α) (lb : List β) : List (α × β) :=
  la.flatMap (fun a => lb.map (fun b => (a, b)))

theorem mem_listProd {α β : Type} {la : List α} {lb : List β} {a : α} {b : β}
    (ha : a ∈ la) (hb : b ∈ lb) : (a, b) ∈ listProd la lb := by
  unfold listProd
  exact List.mem_flatMap.mpr ⟨a, ha, List.mem_map.mpr ⟨b, hb, rfl⟩⟩

theorem nodup_listProd {α β : Type} {la : List α} {lb : List β}
    (ha : la.Nodup) (hb : lb.Nodup) : (listProd la lb).Nodup := by
  induction la with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    simp only [listProd, List.flatMap_cons]
    rw [List.nodup_cons] at ha
    rw [List.nodup_append]
    refine ⟨nodup_map_on hb (fun b1 _ b2 _ h => (Prod.mk.inj h).2), ih ha.2, ?_⟩
    intro p hp1 p' hp2 heq
    subst heq
    rcases List.mem_map.mp hp1 with ⟨b1, _, rfl⟩
    rcases List.mem_flatMap.mp hp2 with ⟨x2, hx2, hp2'⟩
    rcases List.mem_map.mp hp2' with ⟨b2, _, hpair⟩
    have hx_eq : x2 = x := (Prod.mk.inj hpair).1
    exact ha.1 (hx_eq ▸ hx2)

def allBoolFuns {α : Type} [DecidableEq α] : List α → List (α → Bool)
  | [] => [fun _ => false]
  | a :: t =>
    let rest := allBoolFuns t
    rest.map (fun f x => if x = a then false else f x) ++
    rest.map (fun f x => if x = a then true else f x)

theorem allBoolFuns_eq_false_outside {α : Type} [DecidableEq α] :
    ∀ (dom : List α) (f : α → Bool), f ∈ allBoolFuns dom → ∀ x, x ∉ dom → f x = false
  | [], f, hf, _, _ => by
    cases hf with
    | head => rfl
    | tail _ h => cases h
  | a :: t, f, hf, x, hx => by
    unfold allBoolFuns at hf
    have hxa : x ≠ a := fun h => hx (h ▸ List.Mem.head _)
    have hxt : x ∉ t := fun h => hx (List.Mem.tail _ h)
    cases List.mem_append.mp hf with
    | inl h1 =>
      rcases List.mem_map.mp h1 with ⟨g, hg, rfl⟩
      simp [hxa]; exact allBoolFuns_eq_false_outside t g hg x hxt
    | inr h2 =>
      rcases List.mem_map.mp h2 with ⟨g, hg, rfl⟩
      simp [hxa]; exact allBoolFuns_eq_false_outside t g hg x hxt

theorem mem_allBoolFuns {α : Type} [DecidableEq α] :
    ∀ (dom : List α) (f : α → Bool),
      (∀ x, x ∉ dom → f x = false) → f ∈ allBoolFuns dom
  | [], f, h => by
    have hf : f = (fun _ => false) := funext (fun x => h x (by simp))
    rw [hf]; exact List.Mem.head _
  | a :: t, f, h => by
    unfold allBoolFuns
    let f0 : α → Bool := fun x => if x = a then false else f x
    have hf0 : ∀ x, x ∉ t → f0 x = false := by
      intro x hx
      unfold f0
      by_cases hxa : x = a
      · simp [hxa]
      · simp [hxa]; exact h x (fun hm => by cases hm with | head => exact hxa rfl | tail _ ht => exact hx ht)
    have hmem0 : f0 ∈ allBoolFuns t := mem_allBoolFuns t f0 hf0
    cases hfa : f a with
    | false =>
      apply List.mem_append_left
      refine List.mem_map.mpr ⟨f0, hmem0, ?_⟩
      funext x; by_cases hxa : x = a
      · subst hxa; simp [hfa]
      · simp [f0, hxa]
    | true =>
      apply List.mem_append_right
      refine List.mem_map.mpr ⟨f0, hmem0, ?_⟩
      funext x; by_cases hxa : x = a
      · subst hxa; simp [hfa]
      · simp [f0, hxa]

theorem nodup_allBoolFuns {α : Type} [DecidableEq α] :
    ∀ (dom : List α), dom.Nodup → (allBoolFuns dom).Nodup
  | [], _ => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | a :: t, hnd => by
    rw [List.nodup_cons] at hnd
    unfold allBoolFuns
    rw [List.nodup_append]
    have ih := nodup_allBoolFuns t hnd.2
    refine ⟨?_, ?_, ?_⟩
    · apply nodup_map_on ih
      intro g1 hg1 g2 hg2 heq
      funext x
      by_cases hxa : x = a
      · subst hxa
        rw [allBoolFuns_eq_false_outside t g1 hg1 x hnd.1,
            allBoolFuns_eq_false_outside t g2 hg2 x hnd.1]
      · have hval := congrFun heq x
        simp [hxa] at hval; exact hval
    · apply nodup_map_on ih
      intro g1 hg1 g2 hg2 heq
      funext x
      by_cases hxa : x = a
      · subst hxa
        rw [allBoolFuns_eq_false_outside t g1 hg1 x hnd.1,
            allBoolFuns_eq_false_outside t g2 hg2 x hnd.1]
      · have hval := congrFun heq x
        simp [hxa] at hval; exact hval
    · intro f1 hf1 f2 hf2 heq
      subst heq
      rcases List.mem_map.mp hf1 with ⟨g1, _, rfl⟩
      rcases List.mem_map.mp hf2 with ⟨g2, _, h2⟩
      have hval := congrFun h2 a
      simp at hval

/-- Sum invariance under an involution on a complete `Nodup` list. -/
theorem fsum_involution {F : Type} [AOF F] {α : Type}
    {l : List α} (hnd : l.Nodup) (hcomp : ∀ x : α, x ∈ l)
    (φ : α → α) (hinv : ∀ x, φ (φ x) = x) (g : α → F) :
    fsum l (fun x => g (φ x)) = fsum l g := by
  rw [← fsum_map]
  apply fsum_perm
  have hnd' : (l.map φ).Nodup :=
    nodup_map_on hnd (fun x _ y _ h => by
      have := congrArg φ h; rw [hinv, hinv] at this; exact this)
  exact (List.perm_ext_iff_of_nodup hnd' hnd).mpr (fun x => by
    constructor
    · intro _; exact hcomp x
    · intro _; exact List.mem_map.mpr ⟨φ x, hcomp (φ x), hinv x⟩)

/-! ### Exact Square-Lattice Torus `T_{m,n}` and Vertex Types I–VIII -/

abbrev Vertex (m n : Nat) := Fin m × Fin n
abbrev Edge (m n : Nat) := Bool × Fin m × Fin n
abbrev EdgeCfg (m n : Nat) := Edge m n → Bool

def allVertices (m n : Nat) : List (Vertex m n) :=
  listProd (allFin m) (allFin n)

def allEdges (m n : Nat) : List (Edge m n) :=
  listProd [false, true] (allVertices m n)

def allEdgeCfgs (m n : Nat) : List (EdgeCfg m n) :=
  allBoolFuns (allEdges m n)

theorem mem_allVertices (m n : Nat) (v : Vertex m n) : v ∈ allVertices m n :=
  mem_listProd (mem_allFin m v.1) (mem_allFin n v.2)

theorem nodup_allVertices (m n : Nat) : (allVertices m n).Nodup :=
  nodup_listProd (nodup_allFin m) (nodup_allFin n)

theorem mem_allEdges (m n : Nat) (e : Edge m n) : e ∈ allEdges m n := by
  apply mem_listProd
  · cases e.1 <;> simp
  · exact mem_allVertices m n e.2

theorem nodup_allEdges (m n : Nat) : (allEdges m n).Nodup :=
  nodup_listProd (by simp) (nodup_allVertices m n)

theorem mem_allEdgeCfgs (m n : Nat) (σ : EdgeCfg m n) : σ ∈ allEdgeCfgs m n :=
  mem_allBoolFuns (allEdges m n) σ (fun e he => absurd (mem_allEdges m n e) he)

theorem nodup_allEdgeCfgs (m n : Nat) : (allEdgeCfgs m n).Nodup :=
  nodup_allBoolFuns (allEdges m n) (nodup_allEdges m n)

/-- Modular predecessor on `Fin k` (when `k > 0`). -/
def finPred {k : Nat} (i : Fin k) : Fin k :=
  if _h : i.val = 0 then ⟨k - 1, Nat.sub_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt) Nat.zero_lt_one⟩
  else ⟨i.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le i.val 1) i.isLt⟩

/-- Modular successor on `Fin k`. -/
def finSuccMod {k : Nat} (i : Fin k) : Fin k :=
  if h : i.val + 1 < k then ⟨i.val + 1, h⟩
  else ⟨0, Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt⟩

/-- The four edges `(e1, e2, e3, e4) = (East, North, West, South)` incident to vertex `s = (x, y)`
    on the torus `T_{m,n}`, matching Björnberg–Lees Figure 2 (`vertexedges.pdf`) verbatim. -/
def edgeEast  {m n : Nat} (s : Vertex m n) : Edge m n := (false, s.1, s.2)
def edgeNorth {m n : Nat} (s : Vertex m n) : Edge m n := (true,  s.1, s.2)
def edgeWest  {m n : Nat} (s : Vertex m n) : Edge m n := (false, finPred s.1, s.2)
def edgeSouth {m n : Nat} (s : Vertex m n) : Edge m n := (true,  s.1, finPred s.2)

/-- Ice rule at vertex `s`: `σ_E σ_N σ_W σ_S = +1` (even number of incoming arrows). -/
def vertexValid {m n : Nat} (σ : EdgeCfg m n) (s : Vertex m n) : Bool :=
  !(xor (xor (σ (edgeEast s)) (σ (edgeNorth s))) (xor (σ (edgeWest s)) (σ (edgeSouth s))))

def isValid8vx {m n : Nat} (σ : EdgeCfg m n) : Bool :=
  (allVertices m n).all (vertexValid σ)

/-- The eight local arrow configurations I–VIII matching Björnberg–Lees Fig. 1 (`8VMNumerals.pdf`). -/
inductive VertexType8 where
  | I | II | III | IV | V | VI | VII | VIII
  deriving DecidableEq, Repr

/-- Complete arrow reversal `η ↦ -η`. -/
def rev8 : VertexType8 → VertexType8
  | .I => .II   | .II => .I
  | .III => .IV | .IV => .III
  | .V => .VI   | .VI => .V
  | .VII => .VIII | .VIII => .VII

/-- The four weight pairs `A={I,II}, B={III,IV}, C={V,VI}, D={VII,VIII}`. -/
inductive VertexPair where
  | A | B | C | D
  deriving DecidableEq, Repr

def pairOf : VertexType8 → VertexPair
  | .I | .II => .A
  | .III | .IV => .B
  | .V | .VI => .C
  | .VII | .VIII => .D

/-- Classify a valid local arrow configuration `(e1, e2, e3, e4)` into I–VIII.
    Convention: `false = +1 (→ or ↑)`, `true = -1 (← or ↓)`.
    - I:    (+,+,+,+) = (F,F,F,F)    II:   (-,-,-,-) = (T,T,T,T)
    - III:  (+,-,+,-) = (F,T,F,T)    IV:   (-,+,-,+) = (T,F,T,F)
    - V:    (-,+,+,-) = (T,F,F,T)    VI:   (+,-,-,+) = (F,T,T,F)
    - VII:  (-,-,+,+) = (T,T,F,F)    VIII: (+,+,-,-) = (F,F,T,T) -/
def localType8 (e1 e2 e3 _e4 : Bool) : VertexType8 :=
  match e1, e2, e3 with
  | false, false, false => .I
  | true,  true,  true  => .II
  | false, true,  false => .III
  | true,  false, true  => .IV
  | true,  false, false => .V
  | false, true,  true  => .VI
  | true,  true,  false => .VII
  | false, false, true  => .VIII

def vtype8 {m n : Nat} (σ : EdgeCfg m n) (s : Vertex m n) : VertexType8 :=
  localType8 (σ (edgeEast s)) (σ (edgeNorth s)) (σ (edgeWest s)) (σ (edgeSouth s))

def vpair {m n : Nat} (σ : EdgeCfg m n) (s : Vertex m n) : VertexPair :=
  pairOf (vtype8 σ s)

/-- Group operations on `EdgeCfg m n ≅ (ℤ/2ℤ)^E`. -/
def zeroCfg {m n : Nat} : EdgeCfg m n := fun _ => false
def xorCfg {m n : Nat} (σ τ : EdgeCfg m n) : EdgeCfg m n := fun e => xor (σ e) (τ e)

theorem xorCfg_assoc {m n : Nat} (a b c : EdgeCfg m n) :
    xorCfg (xorCfg a b) c = xorCfg a (xorCfg b c) := by
  funext e; unfold xorCfg; cases a e <;> cases b e <;> cases c e <;> rfl

theorem xorCfg_comm {m n : Nat} (a b : EdgeCfg m n) : xorCfg a b = xorCfg b a := by
  funext e; unfold xorCfg; cases a e <;> cases b e <;> rfl

theorem xorCfg_self {m n : Nat} (a : EdgeCfg m n) : xorCfg a a = zeroCfg := by
  funext e; unfold xorCfg zeroCfg; cases a e <;> rfl

theorem xorCfg_invol {m n : Nat} (η σ : EdgeCfg m n) : xorCfg (xorCfg σ η) η = σ := by
  funext e; unfold xorCfg; cases σ e <;> cases η e <;> rfl

theorem zeroCfg_valid (m n : Nat) : isValid8vx (zeroCfg (m := m) (n := n)) = true := by
  unfold isValid8vx
  rw [List.all_eq_true]
  intro s _; rfl

theorem xorCfg_valid {m n : Nat} {σ τ : EdgeCfg m n}
    (hσ : isValid8vx σ = true) (hτ : isValid8vx τ = true) :
    isValid8vx (xorCfg σ τ) = true := by
  unfold isValid8vx at hσ hτ ⊢
  rw [List.all_eq_true] at hσ hτ ⊢
  intro s hs
  have hs1 := hσ s hs
  have hs2 := hτ s hs
  unfold vertexValid at hs1 hs2 ⊢; unfold xorCfg
  revert hs1 hs2
  cases σ (edgeEast s) <;> cases σ (edgeNorth s) <;> cases σ (edgeWest s) <;> cases σ (edgeSouth s) <;>
  cases τ (edgeEast s) <;> cases τ (edgeNorth s) <;> cases τ (edgeWest s) <;> cases τ (edgeSouth s) <;>
  decide

/-- The Klein four-group multiplication on `VertexPair` matches `xorCfg`! -/
def pairXor : VertexPair → VertexPair → VertexPair
  | .A, p => p   | p, .A => p
  | .B, .B => .A | .C, .C => .A | .D, .D => .A
  | .B, .C => .D | .C, .B => .D
  | .B, .D => .C | .D, .B => .C
  | .C, .D => .B | .D, .C => .B

theorem vpair_xorCfg {m n : Nat} (σ τ : EdgeCfg m n) (s : Vertex m n) :
    vpair (xorCfg σ τ) s = pairXor (vpair σ s) (vpair τ s) := by
  unfold vpair vtype8 localType8 xorCfg
  cases σ (edgeEast s) <;> cases σ (edgeNorth s) <;> cases σ (edgeWest s) <;>
  cases τ (edgeEast s) <;> cases τ (edgeNorth s) <;> cases τ (edgeWest s) <;> rfl

/-! ### Exact Events `A^η_C`, `A^{η,ν}_C` and Partition Sums -/

def inSingleEvent {m n : Nat} (η : VertexType8) (C : Vertex m n → Bool) (σ : EdgeCfg m n) : Bool :=
  (allVertices m n).all (fun s => !(C s) || (vtype8 σ s == η || vtype8 σ s == rev8 η))

def inDoubleEvent {m n : Nat} (η ν : VertexType8) (C : Vertex m n → Bool) (σ : EdgeCfg m n) : Bool :=
  (allVertices m n).all (fun s =>
    !(C s) || (vtype8 σ s == η || vtype8 σ s == rev8 η || vtype8 σ s == ν || vtype8 σ s == rev8 ν))

def inPairSetEvent {m n : Nat} (P : VertexPair → Bool) (C : Vertex m n → Bool) (σ : EdgeCfg m n) : Bool :=
  (allVertices m n).all (fun s => !(C s) || P (vpair σ s))

theorem inSingleEvent_eq_pairSet {m n : Nat} (η : VertexType8) (C : Vertex m n → Bool) (σ : EdgeCfg m n) :
    inSingleEvent η C σ = inPairSetEvent (fun p => p == pairOf η) C σ := by
  unfold inSingleEvent inPairSetEvent
  congr 1; funext s
  unfold vpair
  cases C s <;> cases vtype8 σ s <;> cases η <;> rfl

theorem inDoubleEvent_eq_pairSet {m n : Nat} (η ν : VertexType8) (C : Vertex m n → Bool) (σ : EdgeCfg m n) :
    inDoubleEvent η ν C σ = inPairSetEvent (fun p => p == pairOf η || p == pairOf ν) C σ := by
  unfold inDoubleEvent inPairSetEvent
  congr 1; funext s
  unfold vpair
  cases C s <;> cases vtype8 σ s <;> cases η <;> cases ν <;> rfl

section Weights
variable {F : Type} [AOF F]

def pairWeight (a b c d : F) : VertexPair → F
  | .A => a
  | .B => b
  | .C => c
  | .D => d

def rawWeight {m n : Nat} (a b c d : F) (σ : EdgeCfg m n) : F :=
  fprod (allVertices m n) (fun s => pairWeight a b c d (vpair σ s))

def cfgWeight {m n : Nat} (a b c d : F) (σ : EdgeCfg m n) : F :=
  if isValid8vx σ then rawWeight a b c d σ else fzero

def ZPart (m n : Nat) (a b c d : F) : F :=
  fsum (allEdgeCfgs m n) (cfgWeight a b c d)

def ZPairSet (m n : Nat) (a b c d : F) (P : VertexPair → Bool) (C : Vertex m n → Bool) : F :=
  fsum (allEdgeCfgs m n) (fun σ => if inPairSetEvent P C σ then cfgWeight a b c d σ else fzero)

def ZSingle (m n : Nat) (a b c d : F) (η : VertexType8) (C : Vertex m n → Bool) : F :=
  fsum (allEdgeCfgs m n) (fun σ => if inSingleEvent η C σ then cfgWeight a b c d σ else fzero)

def ZDouble (m n : Nat) (a b c d : F) (η ν : VertexType8) (C : Vertex m n → Bool) : F :=
  fsum (allEdgeCfgs m n) (fun σ => if inDoubleEvent η ν C σ then cfgWeight a b c d σ else fzero)

def unionSet {m n : Nat} (C1 C2 : Vertex m n → Bool) : Vertex m n → Bool :=
  fun s => C1 s || C2 s

theorem inPairSetEvent_union {m n : Nat} (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) (σ : EdgeCfg m n) :
    inPairSetEvent P (unionSet C1 C2) σ = (inPairSetEvent P C1 σ && inPairSetEvent P C2 σ) := by
  unfold inPairSetEvent unionSet
  cases h1 : (allVertices m n).all (fun s => !C1 s || P (vpair σ s)) <;>
  cases h2 : (allVertices m n).all (fun s => !C2 s || P (vpair σ s))
  · cases h0 : (allVertices m n).all (fun s => !(C1 s || C2 s) || P (vpair σ s)) with
    | false => rfl
    | true =>
      have h1' : (allVertices m n).all (fun s => !C1 s || P (vpair σ s)) = true := by
        rw [List.all_eq_true] at h0 ⊢; intro s hs
        have := h0 s hs; cases hc1 : C1 s <;> cases hc2 : C2 s <;> simp_all
      rw [h1'] at h1; cases h1
  · cases h0 : (allVertices m n).all (fun s => !(C1 s || C2 s) || P (vpair σ s)) with
    | false => rfl
    | true =>
      have h1' : (allVertices m n).all (fun s => !C1 s || P (vpair σ s)) = true := by
        rw [List.all_eq_true] at h0 ⊢; intro s hs
        have := h0 s hs; cases hc1 : C1 s <;> cases hc2 : C2 s <;> simp_all
      rw [h1'] at h1; cases h1
  · cases h0 : (allVertices m n).all (fun s => !(C1 s || C2 s) || P (vpair σ s)) with
    | false => rfl
    | true =>
      have h2' : (allVertices m n).all (fun s => !C2 s || P (vpair σ s)) = true := by
        rw [List.all_eq_true] at h0 ⊢; intro s hs
        have := h0 s hs; cases hc1 : C1 s <;> cases hc2 : C2 s <;> simp_all
      rw [h2'] at h2; cases h2
  · simp only [Bool.and_true]
    rw [List.all_eq_true] at h1 h2 ⊢; intro s hs
    have a1 := h1 s hs; have a2 := h2 s hs
    cases hc1 : C1 s <;> cases hc2 : C2 s <;> simp_all

/-- Unnormalized GKS covariance `Z · Z_{C1 ∪ C2} - Z_{C1} · Z_{C2}`. -/
def covPairSet (m n : Nat) (a b c d : F) (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) : F :=
  (ZPart m n a b c d ⊠ ZPairSet m n a b c d P (unionSet C1 C2)) ⊟
  (ZPairSet m n a b c d P C1 ⊠ ZPairSet m n a b c d P C2)

def covSingle (m n : Nat) (a b c d : F) (η : VertexType8) (C1 C2 : Vertex m n → Bool) : F :=
  (ZPart m n a b c d ⊠ ZSingle m n a b c d η (unionSet C1 C2)) ⊟
  (ZSingle m n a b c d η C1 ⊠ ZSingle m n a b c d η C2)

def covDouble (m n : Nat) (a b c d : F) (η ν : VertexType8) (C1 C2 : Vertex m n → Bool) : F :=
  (ZPart m n a b c d ⊠ ZDouble m n a b c d η ν (unionSet C1 C2)) ⊟
  (ZDouble m n a b c d η ν C1 ⊠ ZDouble m n a b c d η ν C2)

theorem covSingle_eq_covPairSet (m n : Nat) (a b c d : F) (η : VertexType8) (C1 C2 : Vertex m n → Bool) :
    covSingle m n a b c d η C1 C2 = covPairSet m n a b c d (fun p => p == pairOf η) C1 C2 := by
  unfold covSingle covPairSet ZSingle ZPairSet
  simp only [inSingleEvent_eq_pairSet]

theorem covDouble_eq_covPairSet (m n : Nat) (a b c d : F) (η ν : VertexType8) (C1 C2 : Vertex m n → Bool) :
    covDouble m n a b c d η ν C1 C2 = covPairSet m n a b c d (fun p => p == pairOf η || p == pairOf ν) C1 C2 := by
  unfold covDouble covPairSet ZDouble ZPairSet
  simp only [inDoubleEvent_eq_pairSet]

theorem ZPart_nonneg (m n : Nat) {a b c d : F}
    (ha : fzero ≼ a) (hb : fzero ≼ b) (hc : fzero ≼ c) (hd : fzero ≼ d) :
    fzero ≼ ZPart m n a b c d := by
  apply fsum_nonneg; intro σ _
  unfold cfgWeight
  cases isValid8vx σ with
  | false => exact fle_refl fzero
  | true =>
    apply fprod_nonneg; intro s _
    cases vpair σ s <;> assumption

theorem cov_nonneg_iff_prob_ineq {Z Z1 Z2 Z12 : F} (hZ : fzero ≺ Z) :
    fzero ≼ (Z ⊠ Z12) ⊟ (Z1 ⊠ Z2) ↔ (Z1 ⊘ Z) ⊠ (Z2 ⊘ Z) ≼ (Z12 ⊘ Z) := by
  have hZnz : Z ≠ fzero := Ne.symm (fne_of_lt hZ)
  have hZinv : fzero ≺ finv Z := finv_pos hZ
  have hZinv2 : fzero ≺ finv Z ⊠ finv Z := fmul_pos hZinv hZinv
  rw [fsub_nonneg]
  constructor
  · intro h
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hZinv2)
    have hl : (Z1 ⊠ Z2) ⊠ (finv Z ⊠ finv Z) = (Z1 ⊘ Z) ⊠ (Z2 ⊘ Z) := by
      unfold fdiv
      rw [fmul_assoc, ← fmul_assoc Z2 (finv Z) (finv Z), fmul_comm Z2 (finv Z),
          fmul_assoc (finv Z) Z2 (finv Z), ← fmul_assoc Z1 (finv Z), fmul_comm (finv Z) Z2]
    have hr : (Z ⊠ Z12) ⊠ (finv Z ⊠ finv Z) = Z12 ⊘ Z := by
      unfold fdiv
      rw [fmul_comm Z Z12, fmul_assoc, ← fmul_assoc Z, fmul_inv_cancel hZnz, fone_mul]
    rw [hl, hr] at h1; exact h1
  · intro h
    have hZ2 : fzero ≺ Z ⊠ Z := fmul_pos hZ hZ
    have h1 := fmul_le_mul_of_nonneg_right h (fle_of_lt hZ2)
    have hl : ((Z1 ⊘ Z) ⊠ (Z2 ⊘ Z)) ⊠ (Z ⊠ Z) = Z1 ⊠ Z2 := by
      unfold fdiv
      rw [fmul_assoc (Z1 ⊠ finv Z), ← fmul_assoc (Z2 ⊠ finv Z), fmul_assoc Z2 (finv Z) Z,
          fmul_comm (finv Z) Z, fmul_inv_cancel hZnz, fmul_one,
          fmul_comm Z2 Z, ← fmul_assoc, fmul_assoc Z1 (finv Z) Z,
          fmul_comm (finv Z) Z, fmul_inv_cancel hZnz, fmul_one]
    have hr : (Z12 ⊘ Z) ⊠ (Z ⊠ Z) = Z ⊠ Z12 := by
      unfold fdiv
      rw [fmul_assoc, ← fmul_assoc (finv Z) Z Z, fmul_comm (finv Z) Z,
          fmul_inv_cancel hZnz, fone_mul, fmul_comm]
    rw [hl, hr] at h1; exact h1

end Weights

/-! ## Section 3: Universal Ferromagnetic GKS Theorem via Positive Fourier Cone -/

section UniversalGKS
variable {F : Type} [AOF F]

def spinVal (b : Bool) : F := if b then fneg fone else fone

theorem spinVal_xor (a b : Bool) : spinVal (xor a b) = (spinVal a : F) ⊠ spinVal b := by
  cases a <;> cases b <;> simp [spinVal, fmul_one, fmul_neg, fneg_neg]

/-- A group character `χ : EdgeCfg m n → {±1}`. -/
structure IsChar {m n : Nat} (χ : EdgeCfg m n → F) : Prop where
  val_pm : ∀ σ, χ σ = fone ∨ χ σ = fneg fone
  map_xor : ∀ σ τ, χ (xorCfg σ τ) = χ σ ⊠ χ τ

theorem isChar_one (m n : Nat) : IsChar (fun _ : EdgeCfg m n => (fone : F)) where
  val_pm _ := Or.inl rfl
  map_xor _ _ := (fone_mul fone).symm

theorem isChar_mul {m n : Nat} {χ1 χ2 : EdgeCfg m n → F}
    (h1 : IsChar χ1) (h2 : IsChar χ2) : IsChar (fun σ => χ1 σ ⊠ χ2 σ) where
  val_pm σ := by
    rcases h1.val_pm σ with h | h <;> rcases h2.val_pm σ with k | k <;>
      simp [h, k, fone_mul, fmul_one, fneg_mul_neg]
  map_xor σ τ := by
    rw [h1.map_xor, h2.map_xor]
    rw [fmul_assoc, ← fmul_assoc (χ1 τ), fmul_comm (χ1 τ) (χ2 σ), fmul_assoc, fmul_assoc]

/-- The three vertex characters `χ₁, χ₂, χ₃` at vertex `s`. -/
def chi1 {m n : Nat} (s : Vertex m n) (σ : EdgeCfg m n) : F :=
  spinVal (xor (σ (edgeEast s)) (σ (edgeWest s)))
def chi2 {m n : Nat} (s : Vertex m n) (σ : EdgeCfg m n) : F :=
  spinVal (xor (σ (edgeEast s)) (σ (edgeNorth s)))
def chi3 {m n : Nat} (s : Vertex m n) (σ : EdgeCfg m n) : F :=
  spinVal (xor (σ (edgeNorth s)) (σ (edgeWest s)))

theorem isChar_chi1 {m n : Nat} (s : Vertex m n) : IsChar (chi1 (F := F) s) where
  val_pm σ := by unfold chi1 spinVal; cases xor (σ (edgeEast s)) (σ (edgeWest s)) <;> simp
  map_xor σ τ := by
    unfold chi1 xorCfg
    have h : xor (xor (σ (edgeEast s)) (τ (edgeEast s))) (xor (σ (edgeWest s)) (τ (edgeWest s))) =
             xor (xor (σ (edgeEast s)) (σ (edgeWest s))) (xor (τ (edgeEast s)) (τ (edgeWest s))) := by
      cases σ (edgeEast s) <;> cases τ (edgeEast s) <;> cases σ (edgeWest s) <;> cases τ (edgeWest s) <;> rfl
    rw [h, spinVal_xor]

theorem isChar_chi2 {m n : Nat} (s : Vertex m n) : IsChar (chi2 (F := F) s) where
  val_pm σ := by unfold chi2 spinVal; cases xor (σ (edgeEast s)) (σ (edgeNorth s)) <;> simp
  map_xor σ τ := by
    unfold chi2 xorCfg
    have h : xor (xor (σ (edgeEast s)) (τ (edgeEast s))) (xor (σ (edgeNorth s)) (τ (edgeNorth s))) =
             xor (xor (σ (edgeEast s)) (σ (edgeNorth s))) (xor (τ (edgeEast s)) (τ (edgeNorth s))) := by
      cases σ (edgeEast s) <;> cases τ (edgeEast s) <;> cases σ (edgeNorth s) <;> cases τ (edgeNorth s) <;> rfl
    rw [h, spinVal_xor]

theorem isChar_chi3 {m n : Nat} (s : Vertex m n) : IsChar (chi3 (F := F) s) where
  val_pm σ := by unfold chi3 spinVal; cases xor (σ (edgeNorth s)) (σ (edgeWest s)) <;> simp
  map_xor σ τ := by
    unfold chi3 xorCfg
    have h : xor (xor (σ (edgeNorth s)) (τ (edgeNorth s))) (xor (σ (edgeWest s)) (τ (edgeWest s))) =
             xor (xor (σ (edgeNorth s)) (σ (edgeWest s))) (xor (τ (edgeNorth s)) (τ (edgeWest s))) := by
      cases σ (edgeNorth s) <;> cases τ (edgeNorth s) <;> cases σ (edgeWest s) <;> cases τ (edgeWest s) <;> rfl
    rw [h, spinVal_xor]

/-- Character orthogonality on the finite abelian 2-group `Ω_8vx(m, n)`:
    the sum of ANY character over all valid 8-vertex configurations is non-negative! -/
theorem char_sum_valid_nonneg {m n : Nat} {χ : EdgeCfg m n → F} (hχ : IsChar χ) :
    fzero ≼ fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then χ σ else fzero) := by
  cases Classical.em (∀ σ, isValid8vx σ = true → χ σ = fone) with
  | inl hall =>
    apply fsum_nonneg; intro σ _
    cases hv : isValid8vx σ with
    | false => exact fle_refl fzero
    | true => rw [hall σ hv]; exact fzero_le_one
  | inr hnotall =>
    -- There exists τ ∈ Ω_8vx with χ τ = -1
    have hex : ∃ τ, isValid8vx τ = true ∧ χ τ = fneg fone := by
      apply Classical.byContradiction; intro hno
      apply hnotall; intro σ hσ
      rcases hχ.val_pm σ with h1 | hm1
      · exact h1
      · exact absurd ⟨σ, hσ, hm1⟩ hno
    rcases hex with ⟨τ, hτv, hτm1⟩
    let S := fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then χ σ else fzero)
    have hS_eq : S = fneg S := by
      have hbij := fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n)
        (fun σ => xorCfg σ τ) (xorCfg_invol τ)
        (fun σ => if isValid8vx σ then χ σ else fzero)
      unfold S; symm; rw [fsum_neg, ← hbij]
      apply fsum_congr; intro σ _
      have hv_iff : isValid8vx (xorCfg σ τ) = isValid8vx σ := by
        cases hv : isValid8vx σ with
        | true => exact xorCfg_valid hv hτv
        | false =>
          cases hv2 : isValid8vx (xorCfg σ τ) with
          | false => rfl
          | true =>
            have hback := xorCfg_valid hv2 hτv
            rw [xorCfg_invol] at hback
            rw [hv] at hback; cases hback
      rw [hv_iff]
      cases isValid8vx σ with
      | false => simp [fneg_zero]
      | true => simp [hχ.map_xor, hτm1, fmul_neg, fmul_one]
    have hSz : S = fzero := fzero_of_eq_neg hS_eq
    change fzero ≼ S; rw [hSz]; exact fle_refl fzero

/-- The positive Fourier cone on `Ω_8vx(m, n)`: functions expressible on `Ω_8vx`
    as finite non-negative linear combinations of group characters. -/
def InPosCone {m n : Nat} (φ : EdgeCfg m n → F) : Prop :=
  ∃ terms : List (F × (EdgeCfg m n → F)),
    (∀ t ∈ terms, fzero ≼ t.1 ∧ IsChar t.2) ∧
    (∀ σ, isValid8vx σ = true → φ σ = fsum terms (fun t => t.1 ⊠ t.2 σ))

theorem inPosCone_const {m n : Nat} {c : F} (hc : fzero ≼ c) :
    InPosCone (m := m) (n := n) (fun _ => c) := by
  refine ⟨[(c, fun _ => fone)], ?_, ?_⟩
  · intro t ht
    cases ht with
    | head => exact ⟨hc, isChar_one m n⟩
    | tail _ h => cases h
  · intro σ _; simp [fsum_cons, fsum_nil, fmul_one, fadd_zero]

theorem inPosCone_mul {m n : Nat} {φ1 φ2 : EdgeCfg m n → F}
    (h1 : InPosCone φ1) (h2 : InPosCone φ2) :
    InPosCone (fun σ => φ1 σ ⊠ φ2 σ) := by
  rcases h1 with ⟨t1, ht1, heq1⟩
  rcases h2 with ⟨t2, ht2, heq2⟩
  let terms := (listProd t1 t2).map (fun p => (p.1.1 ⊠ p.2.1, fun σ => p.1.2 σ ⊠ p.2.2 σ))
  refine ⟨terms, ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨⟨a, b⟩, hab, rfl⟩
    unfold listProd at hab
    rcases List.mem_flatMap.mp hab with ⟨a', ha', hb'⟩
    rcases List.mem_map.mp hb' with ⟨b', hb'', heqp⟩
    have ha_eq : a' = a := (Prod.mk.inj heqp).1
    have hb_eq : b' = b := (Prod.mk.inj heqp).2
    subst ha_eq; subst hb_eq
    exact ⟨fmul_nonneg (ht1 a' ha').1 (ht2 b' hb'').1, isChar_mul (ht1 a' ha').2 (ht2 b' hb'').2⟩
  · intro σ hσ
    dsimp only
    rw [heq1 σ hσ, heq2 σ hσ]
    unfold terms
    rw [fsum_map]
    have hprod_sum : ∀ l1 : List (F × (EdgeCfg m n → F)),
        fsum l1 (fun t => t.1 ⊠ t.2 σ) ⊠ fsum t2 (fun t => t.1 ⊠ t.2 σ) =
        fsum (listProd l1 t2) (fun p => (p.1.1 ⊠ p.2.1) ⊠ (p.1.2 σ ⊠ p.2.2 σ)) := by
      intro l1; induction l1 with
      | nil => simp [fsum_nil, fzero_mul, listProd]
      | cons a l ih =>
        simp only [listProd, List.flatMap_cons, fsum_cons, fright_distrib, fsum_append, fsum_map, ih]
        congr 1
        rw [fsum_mul_left]
        apply fsum_congr; intro b _
        rw [fmul_assoc, ← fmul_assoc (a.2 σ), fmul_comm (a.2 σ) b.1, fmul_assoc, fmul_assoc]
    exact hprod_sum t1

theorem inPosCone_fprod {m n : Nat} {α : Type} (l : List α) (g : α → EdgeCfg m n → F)
    (hg : ∀ x ∈ l, InPosCone (g x)) :
    InPosCone (fun σ => fprod l (fun x => g x σ)) := by
  induction l with
  | nil => exact inPosCone_const fzero_le_one
  | cons a t ih =>
    simp only [fprod_cons]
    exact inPosCone_mul (hg a (List.Mem.head _)) (ih (fun x hx => hg x (List.Mem.tail _ hx)))

theorem inPosCone_sum_valid_nonneg {m n : Nat} {φ : EdgeCfg m n → F} (hφ : InPosCone φ) :
    fzero ≼ fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then φ σ else fzero) := by
  rcases hφ with ⟨terms, hterms, heq⟩
  have hrew : fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then φ σ else fzero) =
      fsum terms (fun t => t.1 ⊠ fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then t.2 σ else fzero)) := by
    have h1 : fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then φ σ else fzero) =
        fsum (allEdgeCfgs m n) (fun σ => fsum terms (fun t => if isValid8vx σ then t.1 ⊠ t.2 σ else fzero)) := by
      apply fsum_congr; intro σ _
      cases hv : isValid8vx σ with
      | false => simp [fsum_zero]
      | true => simp [heq σ hv]
    rw [h1, fsum_swap]
    apply fsum_congr; intro t _
    rw [fsum_mul_left]
    apply fsum_congr; intro σ _
    cases isValid8vx σ <;> simp [fmul_zero]
  rw [hrew]
  apply fsum_nonneg; intro t ht
  exact fmul_nonneg (hterms t ht).1 (char_sum_valid_nonneg (hterms t ht).2)

/-- **Universal Duplicate-Variables GKS Inequality on `Ω_8vx(m, n)`**:
    If `W(σ) · W(σ ⊞ η)` lies in the positive Fourier cone for every `η ∈ Ω_8vx`,
    and `F₁, F₂` lie in the positive Fourier cone, then
    `(∑ W) · (∑ W F₁ F₂) ≥ (∑ W F₁) · (∑ W F₂)`. -/
theorem universal_duplicate_GKS {m n : Nat}
    (W F1 F2 : EdgeCfg m n → F)
    (hW : ∀ η, isValid8vx η = true → InPosCone (fun σ => W σ ⊠ W (xorCfg σ η)))
    (hF1 : InPosCone F1) (hF2 : InPosCone F2) :
    fzero ≼
      (fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ else fzero) ⊠
       fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ ⊠ F1 σ ⊠ F2 σ else fzero)) ⊟
      (fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ ⊠ F1 σ else fzero) ⊠
       fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ ⊠ F2 σ else fzero)) := by
  let L := allEdgeCfgs m n
  let V : EdgeCfg m n → Bool := isValid8vx
  -- Step 1: Rewrite LHS - RHS as double sum over σ, τ: W(σ) W(τ) F1(σ) (F2(σ) - F2(τ))
  have hdiff :
      (fsum L (fun σ => if V σ then W σ else fzero) ⊠
       fsum L (fun σ => if V σ then W σ ⊠ F1 σ ⊠ F2 σ else fzero)) ⊟
      (fsum L (fun σ => if V σ then W σ ⊠ F1 σ else fzero) ⊠
       fsum L (fun σ => if V σ then W σ ⊠ F2 σ else fzero)) =
      fsum L (fun σ => fsum L (fun τ =>
        if V σ then (if V τ then W σ ⊠ W τ ⊠ F1 σ ⊠ (F2 σ ⊟ F2 τ) else fzero) else fzero)) := by
    -- Expand first product as ∑_σ ∑_τ (if V σ then if V τ then W σ * W τ * F1 σ * F2 σ else 0 else 0)
    have hp1 :
        fsum L (fun σ => if V σ then W σ else fzero) ⊠
        fsum L (fun σ => if V σ then W σ ⊠ F1 σ ⊠ F2 σ else fzero) =
        fsum L (fun σ => fsum L (fun τ =>
          if V σ then (if V τ then W σ ⊠ W τ ⊠ F1 σ ⊠ F2 σ else fzero) else fzero)) := by
      rw [fmul_comm, fsum_mul_right]
      apply fsum_congr; intro σ _
      rw [fsum_mul_left]
      apply fsum_congr; intro τ _
      cases V σ <;> cases V τ <;> simp [fmul_zero, fzero_mul]
      rw [fmul_comm (W σ ⊠ F1 σ ⊠ F2 σ) (W τ), ← fmul_assoc, ← fmul_assoc, fmul_comm (W τ) (W σ)]
    have hp2 :
        fsum L (fun σ => if V σ then W σ ⊠ F1 σ else fzero) ⊠
        fsum L (fun σ => if V σ then W σ ⊠ F2 σ else fzero) =
        fsum L (fun σ => fsum L (fun τ =>
          if V σ then (if V τ then W σ ⊠ W τ ⊠ F1 σ ⊠ F2 τ else fzero) else fzero)) := by
      rw [fsum_mul_right]
      apply fsum_congr; intro σ _
      rw [fsum_mul_left]
      apply fsum_congr; intro τ _
      cases V σ <;> cases V τ <;> simp [fmul_zero, fzero_mul]
      rw [← fmul_assoc (W σ ⊠ F1 σ), fmul_assoc (W σ) (F1 σ) (W τ), fmul_comm (F1 σ) (W τ), ← fmul_assoc (W σ)]
    rw [hp1, hp2, ← fsum_sub]
    apply fsum_congr; intro σ _
    rw [← fsum_sub]
    apply fsum_congr; intro τ _
    cases V σ <;> cases V τ <;> simp [fsub_self, fmul_sub]
  rw [hdiff]
  -- Step 2: Change variables τ = xorCfg σ η (involution for each σ!), then swap sums
  have hchg :
      fsum L (fun σ => fsum L (fun τ =>
        if V σ then (if V τ then W σ ⊠ W τ ⊠ F1 σ ⊠ (F2 σ ⊟ F2 τ) else fzero) else fzero)) =
      fsum L (fun η => if V η then
        fsum L (fun σ => if V σ then W σ ⊠ W (xorCfg σ η) ⊠ F1 σ ⊠ (F2 σ ⊟ F2 (xorCfg σ η)) else fzero)
        else fzero) := by
    have hinner :
        fsum L (fun σ => fsum L (fun τ =>
          if V σ then (if V τ then W σ ⊠ W τ ⊠ F1 σ ⊠ (F2 σ ⊟ F2 τ) else fzero) else fzero)) =
        fsum L (fun σ => fsum L (fun η =>
          if V η then (if V σ then W σ ⊠ W (xorCfg σ η) ⊠ F1 σ ⊠ (F2 σ ⊟ F2 (xorCfg σ η)) else fzero) else fzero)) := by
      apply fsum_congr; intro σ _
      rw [← fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n)
            (fun η => xorCfg σ η) (fun η => by rw [xorCfg_comm σ η, xorCfg_comm σ (xorCfg η σ), xorCfg_invol])]
      apply fsum_congr; intro η _
      cases hVσ : V σ with
      | false => cases V η <;> simp
      | true =>
        have hVeq : V (xorCfg σ η) = V η := by
          cases hVη : V η with
          | true => exact xorCfg_valid hVσ hVη
          | false =>
            cases hVση : V (xorCfg σ η) with
            | false => rfl
            | true =>
              have hback := xorCfg_valid hVσ hVση
              have heqη : xorCfg σ (xorCfg σ η) = η := by
                rw [xorCfg_comm σ (xorCfg σ η), xorCfg_comm σ η, xorCfg_invol]
              rw [heqη] at hback; change isValid8vx η = false at hVη; rw [hVη] at hback; cases hback

        rw [hVeq]; cases V η <;> simp
    rw [hinner, fsum_swap]
    apply fsum_congr; intro η _
    cases V η <;> simp [fsum_zero]
  rw [hchg]
  -- Step 3: For each valid η, show inner sum over σ is ≥ 0!
  apply fsum_nonneg; intro η _
  cases hVη : V η with
  | false => exact fle_refl fzero
  | true =>
    rcases hF1 with ⟨t1, ht1, heq1⟩
    rcases hF2 with ⟨t2, ht2, heq2⟩
    have hF2diff : ∀ σ, V σ = true →
        F2 σ ⊟ F2 (xorCfg σ η) =
        fsum t2 (fun b => (b.1 ⊠ (fone ⊟ b.2 η)) ⊠ b.2 σ) := by
      intro σ hσ
      rw [heq2 σ hσ, heq2 (xorCfg σ η) (xorCfg_valid hσ hVη), ← fsum_sub]
      apply fsum_congr; intro b hb
      rw [(ht2 b hb).2.map_xor]
      rw [fmul_sub, fmul_one, fsub_mul, fmul_assoc, fmul_comm (b.2 η) (b.2 σ), ← fmul_assoc, fmul_assoc]
    -- Show (fun σ => W σ ⊠ W (xorCfg σ η) ⊠ F1 σ ⊠ (F2 σ ⊟ F2 (xorCfg σ η))) is in InPosCone!
    have hF2cone : InPosCone (fun σ => F2 σ ⊟ F2 (xorCfg σ η)) := by
      refine ⟨t2.map (fun b => (b.1 ⊠ (fone ⊟ b.2 η), b.2)), ?_, ?_⟩
      · intro p hp
        rcases List.mem_map.mp hp with ⟨b, hb, rfl⟩
        refine ⟨fmul_nonneg (ht2 b hb).1 ?_, (ht2 b hb).2⟩
        rcases (ht2 b hb).2.val_pm η with h1 | hm1
        · rw [h1, fsub_self]; exact fle_refl fzero
        · rw [hm1]; unfold fsub; rw [fneg_neg]; exact fle_of_lt ftwo_pos
      · intro σ hσ
        dsimp only
        rw [hF2diff σ hσ, fsum_map]
    have hprod_cone : InPosCone (fun σ => W σ ⊠ W (xorCfg σ η) ⊠ F1 σ ⊠ (F2 σ ⊟ F2 (xorCfg σ η))) :=
      inPosCone_mul (inPosCone_mul (hW η hVη) ⟨t1, ht1, heq1⟩) hF2cone
    exact inPosCone_sum_valid_nonneg hprod_cone

/-! ### Vertex-Level Duplicate-Weight & Indicator Positivity on `F_A` -/

/-- The ferromagnetic cone `F_A` for vertex pair `A = {I, II}`. -/
def InFerroA (a b c d : F) : Prop :=
  fzero ≼ a ∧ fzero ≼ b ∧ fzero ≼ c ∧ fzero ≼ d ∧
  b ≼ a ∧ c ≼ a ∧ d ≼ a ∧
  c ⊠ d ≼ a ⊠ b ∧ b ⊠ d ≼ a ⊠ c ∧ b ⊠ c ≼ a ⊠ d

theorem sq_sub_add_nonneg {a b c d : F}
    (ha : fzero ≼ a) (hb : fzero ≼ b) (hc : fzero ≼ c) (hd : fzero ≼ d)
    (hba : b ≼ a) (hca : c ≼ a) (had : b ⊠ c ≼ a ⊠ d) :
    fzero ≼ (a ⊠ a ⊞ d ⊠ d) ⊟ (b ⊠ b ⊞ c ⊠ c) := by
  cases Classical.em (a = fzero) with
  | inl haz =>
    have hbz : b = fzero := fle_antisymm (haz ▸ hba) hb
    have hcz : c = fzero := fle_antisymm (haz ▸ hca) hc
    rw [haz, hbz, hcz, fzero_mul, fzero_add, fadd_zero, fsub_zero]
    exact fsq_nonneg d
  | inr hanz =>
    have hapos : fzero ≺ a := flt_of_le_of_ne ha (Ne.symm hanz)
    have ha2pos : fzero ≺ a ⊠ a := fmul_pos hapos hapos
    apply fle_of_mul_le_mul_left ha2pos
    rw [fmul_zero]
    -- Key algebraic identity: a^2(a^2+d^2-b^2-c^2) = (a^2-b^2)(a^2-c^2) + ((ad)^2 - (bc)^2)
    have hid : (a ⊠ a) ⊠ ((a ⊠ a ⊞ d ⊠ d) ⊟ (b ⊠ b ⊞ c ⊠ c)) =
        ((a ⊠ a ⊟ b ⊠ b) ⊠ (a ⊠ a ⊟ c ⊠ c)) ⊞ ((a ⊠ d) ⊠ (a ⊠ d) ⊟ (b ⊠ c) ⊠ (b ⊠ c)) := by
      unfold fsub
      simp only [fleft_distrib, fright_distrib, fneg_add, fmul_neg, fneg_mul, fneg_neg]
      -- Simplify by pulling out common terms cleanly using ring associativity/commutativity
      have t1 : (a ⊠ d) ⊠ (a ⊠ d) = (a ⊠ a) ⊠ (d ⊠ d) := by
        rw [fmul_assoc, ← fmul_assoc d a d, fmul_comm d a, fmul_assoc, ← fmul_assoc]
      have t2 : (b ⊠ c) ⊠ (b ⊠ c) = (b ⊠ b) ⊠ (c ⊠ c) := by
        rw [fmul_assoc, ← fmul_assoc c b c, fmul_comm c b, fmul_assoc, ← fmul_assoc]
      rw [t1, t2]
      -- Let A2 = a⊠a, B2 = b⊠b, C2 = c⊠c, D2 = d⊠d
      generalize a ⊠ a = A2; generalize b ⊠ b = B2; generalize c ⊠ c = C2; generalize d ⊠ d = D2
      -- LHS: A2*A2 + A2*D2 + (-(A2*B2) + -(A2*C2))
      -- RHS: (A2*A2 + -(A2*C2) + (-(B2*A2) + B2*C2)) + (A2*D2 + -(B2*C2))
      rw [fmul_comm B2 A2]
      -- Cancel B2*C2 and -(B2*C2) on RHS
      have hcancel :
          (((A2 ⊠ A2 ⊞ fneg (A2 ⊠ C2)) ⊞ (fneg (A2 ⊠ B2) ⊞ B2 ⊠ C2)) ⊞ (A2 ⊠ D2 ⊞ fneg (B2 ⊠ C2))) =
          ((A2 ⊠ A2 ⊞ A2 ⊠ D2) ⊞ (fneg (A2 ⊠ B2) ⊞ fneg (A2 ⊠ C2))) := by
        rw [fadd_assoc (A2 ⊠ A2 ⊞ fneg (A2 ⊠ C2)),
            fadd_assoc (fneg (A2 ⊠ B2)),
            fadd_comm (B2 ⊠ C2) (A2 ⊠ D2 ⊞ fneg (B2 ⊠ C2)),
            fadd_assoc (A2 ⊠ D2), fadd_left_neg, fadd_zero,
            fadd_assoc, ← fadd_assoc (fneg (A2 ⊠ C2)),
            fadd_comm (fneg (A2 ⊠ C2)) (fneg (A2 ⊠ B2)),
            fadd_assoc (fneg (A2 ⊠ B2)),
            fadd_comm (fneg (A2 ⊠ C2)) (A2 ⊠ D2),
            ← fadd_assoc (fneg (A2 ⊠ B2)),
            fadd_comm (fneg (A2 ⊠ B2)) (A2 ⊠ D2),
            fadd_assoc (A2 ⊠ D2), ← fadd_assoc]
      rw [← hcancel]
      apply congrArg (fun x => x ⊞ (A2 ⊠ D2 ⊞ fneg (B2 ⊠ C2)))
      rw [fadd_assoc, ← fadd_assoc (fneg (A2 ⊠ C2)), fadd_comm (fneg (A2 ⊠ C2)) (fneg (A2 ⊠ B2)),
          fadd_assoc (fneg (A2 ⊠ B2)), ← fadd_assoc]
    rw [hid]
    have h1 : fzero ≼ a ⊠ a ⊟ b ⊠ b := by
      rw [fsub_nonneg]; exact fle_trans (fmul_le_mul_of_nonneg_right hba hb) (fmul_le_mul_of_nonneg_left hba ha)
    have h2 : fzero ≼ a ⊠ a ⊟ c ⊠ c := by
      rw [fsub_nonneg]; exact fle_trans (fmul_le_mul_of_nonneg_right hca hc) (fmul_le_mul_of_nonneg_left hca ha)
    have h3 : fzero ≼ (a ⊠ d) ⊠ (a ⊠ d) ⊟ (b ⊠ c) ⊠ (b ⊠ c) := by
      rw [fsub_nonneg]
      exact fle_trans (fmul_le_mul_of_nonneg_right had (fmul_nonneg hb hc))
                      (fmul_le_mul_of_nonneg_left had (fmul_nonneg ha hd))
    exact fadd_nonneg (fmul_nonneg h1 h2) h3

/-- Four times the local character values at vertex `s` match `pairWeight`! -/
theorem chi_values_at_vpair {m n : Nat} (σ : EdgeCfg m n) (s : Vertex m n) :
    (vpair σ s = .A → chi1 (F := F) s σ = fone ∧ chi2 (F := F) s σ = fone ∧ chi3 (F := F) s σ = fone) ∧
    (vpair σ s = .B → chi1 (F := F) s σ = fone ∧ chi2 (F := F) s σ = fneg fone ∧ chi3 (F := F) s σ = fneg fone) ∧
    (vpair σ s = .C → chi1 (F := F) s σ = fneg fone ∧ chi2 (F := F) s σ = fneg fone ∧ chi3 (F := F) s σ = fone) ∧
    (vpair σ s = .D → chi1 (F := F) s σ = fneg fone ∧ chi2 (F := F) s σ = fone ∧ chi3 (F := F) s σ = fneg fone) := by
  unfold vpair vtype8 localType8 chi1 chi2 chi3 spinVal
  cases σ (edgeEast s) <;> cases σ (edgeNorth s) <;> cases σ (edgeWest s) <;> simp [pairOf]

/-- Abelian-group helper identities for the 4-term Walsh–Hadamard expansion. -/
private theorem wh_add_sub (x y : F) : (x ⊞ y) ⊞ (x ⊟ y) = x ⊞ x := by
  unfold fsub
  rw [fadd_assoc, ← fadd_assoc y, fadd_comm y x, fadd_assoc x, fadd_right_neg, fadd_zero]

private theorem wh_add_neg_sub (x y : F) : (x ⊞ y) ⊞ fneg (x ⊟ y) = y ⊞ y := by
  unfold fsub
  rw [fneg_add, fneg_neg, fadd_assoc, ← fadd_assoc y, fadd_comm y (fneg x),
      ← fadd_assoc x, ← fadd_assoc x, fadd_right_neg, fzero_add]

private theorem wh_4_sum (x y : F) : ((x ⊞ y) ⊞ (x ⊞ y)) ⊞ ((x ⊟ y) ⊞ (x ⊟ y)) =
    ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ x := by
  have h1 : ((x ⊞ y) ⊞ (x ⊞ y)) ⊞ ((x ⊟ y) ⊞ (x ⊟ y)) =
      ((x ⊞ y) ⊞ (x ⊟ y)) ⊞ ((x ⊞ y) ⊞ (x ⊟ y)) := by
    rw [fadd_assoc (x ⊞ y) (x ⊞ y), fadd_comm (x ⊞ y) ((x ⊟ y) ⊞ (x ⊟ y)),
        fadd_assoc (x ⊟ y), fadd_comm (x ⊟ y) (x ⊞ y), ← fadd_assoc]
  rw [h1, wh_add_sub, fleft_distrib, fmul_one, fright_distrib, fright_distrib, fone_mul]

private theorem wh_pair_add_sub (a b c d : F) :
    ((a ⊞ d) ⊟ (b ⊞ c)) ⊞ ((a ⊞ c) ⊟ (b ⊞ d)) = (a ⊟ b) ⊞ (a ⊟ b) := by
  unfold fsub; simp only [fneg_add]
  have l1 : (a ⊞ d) ⊞ (fneg b ⊞ fneg c) = (a ⊞ fneg b) ⊞ (d ⊞ fneg c) := by
    rw [fadd_assoc, ← fadd_assoc d, fadd_comm d (fneg b), fadd_assoc (fneg b), ← fadd_assoc]
  have l2 : (a ⊞ c) ⊞ (fneg b ⊞ fneg d) = (a ⊞ fneg b) ⊞ (c ⊞ fneg d) := by
    rw [fadd_assoc, ← fadd_assoc c, fadd_comm c (fneg b), fadd_assoc (fneg b), ← fadd_assoc]
  rw [l1, l2, fadd_assoc (a ⊞ fneg b), ← fadd_assoc (d ⊞ fneg c),
      fadd_comm (d ⊞ fneg c) (a ⊞ fneg b), fadd_assoc (a ⊞ fneg b),
      fadd_assoc d, ← fadd_assoc (fneg c), fadd_left_neg, fzero_add, fadd_right_neg, fadd_zero]

private theorem wh_pair_neg_sub (a b c d : F) :
    fneg ((a ⊞ d) ⊟ (b ⊞ c)) ⊞ fneg ((a ⊞ c) ⊟ (b ⊞ d)) = (b ⊟ a) ⊞ (b ⊟ a) := by
  have h1 : ∀ u v : F, fneg (u ⊟ v) = v ⊟ u := by
    intro u v; unfold fsub; rw [fneg_add, fneg_neg, fadd_comm]
  rw [h1, h1]
  exact wh_pair_add_sub b a d c

private theorem wh_pair_mixed1 (a b c d : F) :
    fneg ((a ⊞ d) ⊟ (b ⊞ c)) ⊞ ((a ⊞ c) ⊟ (b ⊞ d)) = (c ⊟ d) ⊞ (c ⊟ d) := by
  have h1 : fneg ((a ⊞ d) ⊟ (b ⊞ c)) = (c ⊞ b) ⊟ (d ⊞ a) := by
    unfold fsub; rw [fneg_add, fneg_neg, fadd_comm, fadd_comm b c, fadd_comm a d]
  have h2 : (a ⊞ c) ⊟ (b ⊞ d) = (c ⊞ a) ⊟ (d ⊞ b) := by
    rw [fadd_comm a c, fadd_comm b d]
  rw [h1, h2]; exact wh_pair_add_sub c d a b

private theorem wh_pair_mixed2 (a b c d : F) :
    ((a ⊞ d) ⊟ (b ⊞ c)) ⊞ fneg ((a ⊞ c) ⊟ (b ⊞ d)) = (d ⊟ c) ⊞ (d ⊟ c) := by
  have h1 : (a ⊞ d) ⊟ (b ⊞ c) = (d ⊞ a) ⊟ (c ⊞ b) := by
    rw [fadd_comm a d, fadd_comm b c]
  have h2 : fneg ((a ⊞ c) ⊟ (b ⊞ d)) = (d ⊞ b) ⊟ (c ⊞ a) := by
    unfold fsub; rw [fneg_add, fneg_neg, fadd_comm, fadd_comm b d, fadd_comm a c]
  rw [h1, h2]; exact wh_pair_add_sub d c b a

private theorem wh_4_factor (x : F) :
    ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ x = (fone ⊞ fone) ⊠ (x ⊞ x) := by
  rw [fmul_assoc, fmul_comm (fone ⊞ fone) x, fleft_distrib, fmul_one]

/-- Key vertex duplicate-weight Fourier-cone lemma on `F_A`:
    For every `η`, `4 · w(σ_s) · w((σ ⊞ η)_s)` lies in `InPosCone`! -/
theorem vertex_dup_weight_inPosCone {m n : Nat} {a b c d : F} (hF : InFerroA a b c d)
    (s : Vertex m n) (η : EdgeCfg m n) :
    InPosCone (fun σ => ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠
      (pairWeight a b c d (vpair σ s) ⊠ pairWeight a b c d (vpair (xorCfg σ η) s))) := by
  rcases hF with ⟨ha, hb, hc, hd, hba, hca, hda, habcd, hacbd, hadbc⟩
  have h2 := ftwo_pos (F := F)
  cases hη : vpair η s with
  | A =>
    let c0 := (a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ c ⊞ d ⊠ d)
    let c1 := (a ⊠ a ⊞ b ⊠ b) ⊟ (c ⊠ c ⊞ d ⊠ d)
    let c2 := (a ⊠ a ⊞ d ⊠ d) ⊟ (b ⊠ b ⊞ c ⊠ c)
    let c3 := (a ⊠ a ⊞ c ⊠ c) ⊟ (b ⊠ b ⊞ d ⊠ d)
    refine ⟨[(c0, fun _ => fone), (c1, chi1 s), (c2, chi2 s), (c3, chi3 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨fadd_nonneg (fadd_nonneg (fsq_nonneg a) (fsq_nonneg b))
                           (fadd_nonneg (fsq_nonneg c) (fsq_nonneg d)), isChar_one m n⟩
      · exact ⟨sq_sub_add_nonneg ha hc hd hb hca hda habcd, isChar_chi1 s⟩
      · exact ⟨sq_sub_add_nonneg ha hb hc hd hba hca hadbc, isChar_chi2 s⟩
      · exact ⟨sq_sub_add_nonneg ha hb hd hc hba hda hacbd, isChar_chi3 s⟩
    · intro σ _
      dsimp only
      rw [vpair_xorCfg, hη]
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fmul_one]
      cases hp : vpair σ s with
      | A =>
        rcases hchi.1 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp only [pairXor, pairWeight, fmul_one]
        rw [← fadd_assoc c0 c1 (c2 ⊞ c3)]
        have g1 : c0 ⊞ c1 = (a ⊠ a ⊞ b ⊠ b) ⊞ (a ⊠ a ⊞ b ⊠ b) := wh_add_sub _ _
        have g2 : c2 ⊞ c3 = (a ⊠ a ⊟ b ⊠ b) ⊞ (a ⊠ a ⊟ b ⊠ b) := wh_pair_add_sub _ _ _ _
        rw [g1, g2, wh_4_sum]
      | B =>
        rcases hchi.2.1 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp only [pairXor, pairWeight, fmul_one, fmul_neg]
        rw [← fadd_assoc c0 c1 (fneg c2 ⊞ fneg c3)]
        have g1 : c0 ⊞ c1 = (b ⊠ b ⊞ a ⊠ a) ⊞ (b ⊠ b ⊞ a ⊠ a) := by
          rw [wh_add_sub, fadd_comm (a ⊠ a) (b ⊠ b)]
        have g2 : fneg c2 ⊞ fneg c3 = (b ⊠ b ⊟ a ⊠ a) ⊞ (b ⊠ b ⊟ a ⊠ a) := wh_pair_neg_sub _ _ _ _
        rw [g1, g2, wh_4_sum]
      | C =>
        rcases hchi.2.2.1 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp only [pairXor, pairWeight, fmul_one, fmul_neg]
        rw [← fadd_assoc c0 (fneg c1) (fneg c2 ⊞ c3)]
        have g1 : c0 ⊞ fneg c1 = (c ⊠ c ⊞ d ⊠ d) ⊞ (c ⊠ c ⊞ d ⊠ d) := wh_add_neg_sub _ _
        have g2 : fneg c2 ⊞ c3 = (c ⊠ c ⊟ d ⊠ d) ⊞ (c ⊠ c ⊟ d ⊠ d) := wh_pair_mixed1 _ _ _ _
        rw [g1, g2, wh_4_sum]
      | D =>
        rcases hchi.2.2.2 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp only [pairXor, pairWeight, fmul_one, fmul_neg]
        rw [← fadd_assoc c0 (fneg c1) (c2 ⊞ fneg c3)]
        have g1 : c0 ⊞ fneg c1 = (d ⊠ d ⊞ c ⊠ c) ⊞ (d ⊠ d ⊞ c ⊠ c) := by
          rw [wh_add_neg_sub, fadd_comm (c ⊠ c) (d ⊠ d)]
        have g2 : c2 ⊞ fneg c3 = (d ⊠ d ⊟ c ⊠ c) ⊞ (d ⊠ d ⊟ c ⊠ c) := wh_pair_mixed2 _ _ _ _
        rw [g1, g2, wh_4_sum]
  | B =>
    let k0 := (fone ⊞ fone) ⊠ (a ⊠ b ⊞ c ⊠ d)
    let k1 := (fone ⊞ fone) ⊠ (a ⊠ b ⊟ c ⊠ d)
    refine ⟨[(k0, fun _ => fone), (k1, chi1 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨fmul_nonneg (fle_of_lt h2) (fadd_nonneg (fmul_nonneg ha hb) (fmul_nonneg hc hd)), isChar_one m n⟩
      · exact ⟨fmul_nonneg (fle_of_lt h2) (fsub_nonneg.mpr habcd), isChar_chi1 s⟩
    · intro σ _
      dsimp only; rw [vpair_xorCfg, hη]
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fmul_one]
      cases hp : vpair σ s with
      | A =>
        rw [(hchi.1 hp).1]; simp only [pairXor, pairWeight, fmul_one]
        unfold k0 k1; rw [← fleft_distrib, wh_add_sub, wh_4_factor]
      | B =>
        rw [(hchi.2.1 hp).1]; simp only [pairXor, pairWeight, fmul_one]
        unfold k0 k1; rw [← fleft_distrib, wh_add_sub, fmul_comm b a, wh_4_factor]
      | C =>
        rw [(hchi.2.2.1 hp).1]; simp only [pairXor, pairWeight, fmul_neg, fmul_one]
        unfold k0 k1; rw [← fmul_neg, ← fleft_distrib, wh_add_neg_sub, wh_4_factor]
      | D =>
        rw [(hchi.2.2.2 hp).1]; simp only [pairXor, pairWeight, fmul_neg, fmul_one]
        unfold k0 k1; rw [← fmul_neg, ← fleft_distrib, wh_add_neg_sub, fmul_comm d c, wh_4_factor]
  | C =>
    let k0 := (fone ⊞ fone) ⊠ (a ⊠ c ⊞ b ⊠ d)
    let k3 := (fone ⊞ fone) ⊠ (a ⊠ c ⊟ b ⊠ d)
    refine ⟨[(k0, fun _ => fone), (k3, chi3 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨fmul_nonneg (fle_of_lt h2) (fadd_nonneg (fmul_nonneg ha hc) (fmul_nonneg hb hd)), isChar_one m n⟩
      · exact ⟨fmul_nonneg (fle_of_lt h2) (fsub_nonneg.mpr hacbd), isChar_chi3 s⟩
    · intro σ _
      dsimp only; rw [vpair_xorCfg, hη]
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fmul_one]
      cases hp : vpair σ s with
      | A =>
        rw [(hchi.1 hp).2.2]; simp only [pairXor, pairWeight, fmul_one]
        unfold k0 k3; rw [← fleft_distrib, wh_add_sub, wh_4_factor]
      | C =>
        rw [(hchi.2.2.1 hp).2.2]; simp only [pairXor, pairWeight, fmul_one]
        unfold k0 k3; rw [← fleft_distrib, wh_add_sub, fmul_comm c a, wh_4_factor]
      | B =>
        rw [(hchi.2.1 hp).2.2]; simp only [pairXor, pairWeight, fmul_neg, fmul_one]
        unfold k0 k3; rw [← fmul_neg, ← fleft_distrib, wh_add_neg_sub, wh_4_factor]
      | D =>
        rw [(hchi.2.2.2 hp).2.2]; simp only [pairXor, pairWeight, fmul_neg, fmul_one]
        unfold k0 k3; rw [← fmul_neg, ← fleft_distrib, wh_add_neg_sub, fmul_comm d b, wh_4_factor]
  | D =>
    let k0 := (fone ⊞ fone) ⊠ (a ⊠ d ⊞ b ⊠ c)
    let k2 := (fone ⊞ fone) ⊠ (a ⊠ d ⊟ b ⊠ c)
    refine ⟨[(k0, fun _ => fone), (k2, chi2 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨fmul_nonneg (fle_of_lt h2) (fadd_nonneg (fmul_nonneg ha hd) (fmul_nonneg hb hc)), isChar_one m n⟩
      · exact ⟨fmul_nonneg (fle_of_lt h2) (fsub_nonneg.mpr hadbc), isChar_chi2 s⟩
    · intro σ _
      dsimp only; rw [vpair_xorCfg, hη]
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fmul_one]
      cases hp : vpair σ s with
      | A =>
        rw [(hchi.1 hp).2.1]; simp only [pairXor, pairWeight, fmul_one]
        unfold k0 k2; rw [← fleft_distrib, wh_add_sub, wh_4_factor]
      | D =>
        rw [(hchi.2.2.2 hp).2.1]; simp only [pairXor, pairWeight, fmul_one]
        unfold k0 k2; rw [← fleft_distrib, wh_add_sub, fmul_comm d a, wh_4_factor]
      | B =>
        rw [(hchi.2.1 hp).2.1]; simp only [pairXor, pairWeight, fmul_neg, fmul_one]
        unfold k0 k2; rw [← fmul_neg, ← fleft_distrib, wh_add_neg_sub, wh_4_factor]
      | C =>
        rw [(hchi.2.2.1 hp).2.1]; simp only [pairXor, pairWeight, fmul_neg, fmul_one]
        unfold k0 k2; rw [← fmul_neg, ← fleft_distrib, wh_add_neg_sub, fmul_comm c b, wh_4_factor]

/-- Scaling by a positive constant preserves `InPosCone` (dividing by `c > 0`). -/
theorem inPosCone_scale {m n : Nat} {c : F} (hc : fzero ≺ c) {φ : EdgeCfg m n → F}
    (hφ : InPosCone (fun σ => c ⊠ φ σ)) : InPosCone φ := by
  rcases hφ with ⟨terms, hterms, heq⟩
  refine ⟨terms.map (fun t => (finv c ⊠ t.1, t.2)), ?_, ?_⟩
  · intro t ht
    rcases List.mem_map.mp ht with ⟨p, hp, rfl⟩
    exact ⟨fmul_nonneg (fle_of_lt (finv_pos hc)) (hterms p hp).1, (hterms p hp).2⟩
  · intro σ hσ
    rw [fsum_map]
    have h1 := congrArg (fun x => finv c ⊠ x) (heq σ hσ)
    rw [← fmul_assoc, fmul_comm (finv c) c, fmul_inv_cancel (Ne.symm (fne_of_lt hc)),
        fone_mul, fsum_mul_left] at h1
    rw [h1]
    apply fsum_congr; intro p _
    rw [fmul_assoc]

/-- The local indicator of pair `A`, `{A,B}`, `{A,C}`, or `{A,D}` at vertex `s` lies in `InPosCone`. -/
def isPosPairSetA (P : VertexPair → Bool) : Prop :=
  P = (fun p => p == .A) ∨
  P = (fun p => p == .A || p == .B) ∨
  P = (fun p => p == .A || p == .C) ∨
  P = (fun p => p == .A || p == .D)

theorem local_ind_inPosCone_A {m n : Nat} {P : VertexPair → Bool} (hP : isPosPairSetA P)
    (s : Vertex m n) :
    InPosCone (fun σ => if P (vpair σ s) then (fone : F) else fzero) := by
  have h2 := ftwo_pos (F := F)
  have h4 := ffour_pos (F := F)
  have h4eq : ((fone : F) ⊞ fone) ⊠ (fone ⊞ fone) = ((fone ⊞ fone) ⊞ (fone ⊞ fone)) := by
    rw [fleft_distrib, fmul_one]
  rcases hP with rfl | rfl | rfl | rfl
  · -- Single A: 4 * 1_A = 1 + chi1 + chi2 + chi3
    apply inPosCone_scale h4
    refine ⟨[(fone, fun _ => fone), (fone, chi1 s), (fone, chi2 s), (fone, chi3 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl | rfl | rfl
      · exact ⟨fzero_le_one, isChar_one m n⟩
      · exact ⟨fzero_le_one, isChar_chi1 s⟩
      · exact ⟨fzero_le_one, isChar_chi2 s⟩
      · exact ⟨fzero_le_one, isChar_chi3 s⟩
    · intro σ _
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fone_mul]
      cases hp : vpair σ s with
      | A =>
        rcases hchi.1 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp [fmul_one, h4eq, fadd_assoc]
      | B =>
        rcases hchi.2.1 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp [fmul_zero]
        rw [← fadd_assoc fone (fneg fone), fadd_right_neg, fzero_add, fadd_right_neg]
      | C =>
        rcases hchi.2.2.1 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp [fmul_zero]
        rw [← fadd_assoc, fadd_right_neg, fzero_add, fadd_left_neg]
      | D =>
        rcases hchi.2.2.2 hp with ⟨h1, h2', h3⟩
        rw [h1, h2', h3]; simp [fmul_zero]
        rw [← fadd_assoc, fadd_right_neg, fzero_add]
  · -- {A, B}: 2 * 1_{AB} = 1 + chi1
    apply inPosCone_scale h2
    refine ⟨[(fone, fun _ => fone), (fone, chi1 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨fzero_le_one, isChar_one m n⟩
      · exact ⟨fzero_le_one, isChar_chi1 s⟩
    · intro σ _
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fone_mul]
      cases hp : vpair σ s with
      | A => rw [(hchi.1 hp).1]; simp [fmul_one]
      | B => rw [(hchi.2.1 hp).1]; simp [fmul_one]
      | C => rw [(hchi.2.2.1 hp).1]; simp [fmul_zero, fadd_right_neg]
      | D => rw [(hchi.2.2.2 hp).1]; simp [fmul_zero, fadd_right_neg]
  · -- {A, C}: 2 * 1_{AC} = 1 + chi3
    apply inPosCone_scale h2
    refine ⟨[(fone, fun _ => fone), (fone, chi3 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨fzero_le_one, isChar_one m n⟩
      · exact ⟨fzero_le_one, isChar_chi3 s⟩
    · intro σ _
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fone_mul]
      cases hp : vpair σ s with
      | A => rw [(hchi.1 hp).2.2]; simp [fmul_one]
      | C => rw [(hchi.2.2.1 hp).2.2]; simp [fmul_one]
      | B => rw [(hchi.2.1 hp).2.2]; simp [fmul_zero, fadd_right_neg]
      | D => rw [(hchi.2.2.2 hp).2.2]; simp [fmul_zero, fadd_right_neg]
  · -- {A, D}: 2 * 1_{AD} = 1 + chi2
    apply inPosCone_scale h2
    refine ⟨[(fone, fun _ => fone), (fone, chi2 s)], ?_, ?_⟩
    · intro t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
      rcases ht with rfl | rfl
      · exact ⟨fzero_le_one, isChar_one m n⟩
      · exact ⟨fzero_le_one, isChar_chi2 s⟩
    · intro σ _
      have hchi := chi_values_at_vpair (F := F) σ s
      simp only [fsum_cons, fsum_nil, fadd_zero, fone_mul]
      cases hp : vpair σ s with
      | A => rw [(hchi.1 hp).2.1]; simp [fmul_one]
      | D => rw [(hchi.2.2.2 hp).2.1]; simp [fmul_one]
      | B => rw [(hchi.2.1 hp).2.1]; simp [fmul_zero, fadd_right_neg]
      | C => rw [(hchi.2.2.1 hp).2.1]; simp [fmul_zero, fadd_right_neg]

theorem event_ind_eq_fprod {m n : Nat} (P : VertexPair → Bool) (C : Vertex m n → Bool) (σ : EdgeCfg m n) :
    (if inPairSetEvent P C σ then (fone : F) else fzero) =
    fprod (allVertices m n) (fun s => if !(C s) || P (vpair σ s) then fone else fzero) := by
  unfold inPairSetEvent
  have hgen : ∀ l : List (Vertex m n),
      (if l.all (fun s => !C s || P (vpair σ s)) then (fone : F) else fzero) =
      fprod l (fun s => if !C s || P (vpair σ s) then fone else fzero) := by
    intro l; induction l with
    | nil => rfl
    | cons s t ih =>
      simp only [List.all_cons, fprod_cons]
      by_cases hb : (!C s || P (vpair σ s)) = true
      · simp only [hb, Bool.true_and, ite_true, fone_mul, ih]
      · have hbf : (!C s || P (vpair σ s)) = false := by cases h : (!C s || P (vpair σ s)) <;> simp_all
        simp only [hbf, Bool.false_and, Bool.false_eq_true, ite_false, fzero_mul]
  exact hgen (allVertices m n)

theorem event_ind_inPosCone_A {m n : Nat} {P : VertexPair → Bool} (hP : isPosPairSetA P)
    (C : Vertex m n → Bool) :
    InPosCone (fun σ => if inPairSetEvent P C σ then (fone : F) else fzero) := by
  have heq : (fun σ => if inPairSetEvent P C σ then (fone : F) else fzero) =
      (fun σ => fprod (allVertices m n) (fun s => if !(C s) || P (vpair σ s) then fone else fzero)) := by
    funext σ; exact event_ind_eq_fprod P C σ
  rw [heq]
  apply inPosCone_fprod
  intro s _
  cases hCs : C s with
  | false =>
    simp only [Bool.not_false, Bool.true_or, ite_true]
    exact inPosCone_const fzero_le_one
  | true =>
    simp only [Bool.not_true, Bool.false_or]
    exact local_ind_inPosCone_A hP s

/-- **Theorem 1 (`ferro_GKS_A`)**:
    For EVERY finite torus `T_{m,n}`, EVERY `(a,b,c,d) ∈ F_A`, EVERY `P ∈ {A, AB, AC, AD}`,
    and EVERY `C1, C2 ⊆ V` (NO topological side condition required!),
    `Z · Z_{C1 ∪ C2}^{(P)} ≥ Z_{C1}^{(P)} · Z_{C2}^{(P)}`. -/
theorem ferro_GKS_A (m n : Nat) {a b c d : F} (hF : InFerroA a b c d)
    {P : VertexPair → Bool} (hP : isPosPairSetA P) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ covPairSet m n a b c d P C1 C2 := by
  let W : EdgeCfg m n → F := rawWeight a b c d
  let F1 := fun σ => if inPairSetEvent P C1 σ then (fone : F) else fzero
  let F2 := fun σ => if inPairSetEvent P C2 σ then (fone : F) else fzero
  have hW : ∀ η, isValid8vx η = true → InPosCone (fun σ => W σ ⊠ W (xorCfg σ η)) := by
    intro η _
    have hprod_eq : (fun σ => W σ ⊠ W (xorCfg σ η)) =
        (fun σ => fprod (allVertices m n) (fun s =>
          pairWeight a b c d (vpair σ s) ⊠ pairWeight a b c d (vpair (xorCfg σ η) s))) := by
      funext σ; unfold W rawWeight; exact (fprod_mul _ _ _).symm
    rw [hprod_eq]
    apply inPosCone_fprod
    intro s _
    exact inPosCone_scale (ffour_pos (F := F)) (vertex_dup_weight_inPosCone hF s η)
  have hGKS := universal_duplicate_GKS W F1 F2 hW
    (event_ind_inPosCone_A hP C1) (event_ind_inPosCone_A hP C2)
  -- Identify sums with ZPart and ZPairSet
  have s0 : fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ else fzero) = ZPart m n a b c d := rfl
  have s1 : fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ ⊠ F1 σ else fzero) =
      ZPairSet m n a b c d P C1 := by
    apply fsum_congr; intro σ _; unfold cfgWeight F1 W
    cases isValid8vx σ <;> cases inPairSetEvent P C1 σ <;> simp [fmul_one, fmul_zero]
  have s2 : fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ ⊠ F2 σ else fzero) =
      ZPairSet m n a b c d P C2 := by
    apply fsum_congr; intro σ _; unfold cfgWeight F2 W
    cases isValid8vx σ <;> cases inPairSetEvent P C2 σ <;> simp [fmul_one, fmul_zero]
  have s12 : fsum (allEdgeCfgs m n) (fun σ => if isValid8vx σ then W σ ⊠ F1 σ ⊠ F2 σ else fzero) =
      ZPairSet m n a b c d P (unionSet C1 C2) := by
    apply fsum_congr; intro σ _; unfold cfgWeight F1 F2 W
    rw [inPairSetEvent_union]
    cases isValid8vx σ <;> cases inPairSetEvent P C1 σ <;> cases inPairSetEvent P C2 σ <;>
      simp [fmul_one, fmul_zero]
  rw [s0, s1, s2, s12] at hGKS
  exact hGKS

/-! ### Gauge Symmetries: Vertical-Edge Flip (All Tori) & Checkerboard Gauge (Even Tori) -/

/-- Vertical-edge flip involution on ANY torus `T_{m,n}`: swaps `A ↔ B` and `C ↔ D`. -/
def flipVert {m n : Nat} (σ : EdgeCfg m n) : EdgeCfg m n :=
  fun e => if e.1 then !(σ e) else σ e

theorem flipVert_invol {m n : Nat} (σ : EdgeCfg m n) : flipVert (flipVert σ) = σ := by
  funext e; unfold flipVert; cases e.1 <;> cases σ e <;> rfl

theorem flipVert_valid {m n : Nat} (σ : EdgeCfg m n) : isValid8vx (flipVert σ) = isValid8vx σ := by
  unfold isValid8vx
  congr 1; funext s
  unfold vertexValid flipVert edgeEast edgeNorth edgeWest edgeSouth
  cases σ (false, s.1, s.2) <;> cases σ (true, s.1, s.2) <;>
  cases σ (false, finPred s.1, s.2) <;> cases σ (true, s.1, finPred s.2) <;> rfl

def swapAB : VertexPair → VertexPair
  | .A => .B | .B => .A | .C => .D | .D => .C

theorem vpair_flipVert {m n : Nat} (σ : EdgeCfg m n) (s : Vertex m n) :
    vpair (flipVert σ) s = swapAB (vpair σ s) := by
  unfold vpair vtype8 localType8 flipVert edgeEast edgeNorth edgeWest swapAB
  cases σ (false, s.1, s.2) <;> cases σ (true, s.1, s.2) <;> cases σ (false, finPred s.1, s.2) <;> rfl

theorem covPairSet_swapAB (m n : Nat) (a b c d : F) (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) :
    covPairSet m n a b c d P C1 C2 =
    covPairSet m n b a d c (fun p => P (swapAB p)) C1 C2 := by
  have hW : ∀ σ : EdgeCfg m n, cfgWeight a b c d (flipVert σ) = cfgWeight b a d c σ := by
    intro σ; unfold cfgWeight rawWeight
    rw [flipVert_valid]
    cases isValid8vx σ with
    | false => rfl
    | true =>
      apply fprod_congr; intro s _
      rw [vpair_flipVert]; cases vpair σ s <;> rfl
  have hE : ∀ (C : Vertex m n → Bool) (σ : EdgeCfg m n), inPairSetEvent P C (flipVert σ) = inPairSetEvent (fun p => P (swapAB p)) C σ := by
    intro C σ; unfold inPairSetEvent
    congr 1; funext s; rw [vpair_flipVert]
  have hZ : ZPart m n a b c d = ZPart m n b a d c := by
    unfold ZPart
    rw [← fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n) flipVert flipVert_invol]
    exact fsum_congr (fun σ _ => hW σ)
  have hZP : ∀ C, ZPairSet m n a b c d P C = ZPairSet m n b a d c (fun p => P (swapAB p)) C := by
    intro C; unfold ZPairSet
    rw [← fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n) flipVert flipVert_invol]
    apply fsum_congr; intro σ _
    rw [hE, hW]
  unfold covPairSet
  rw [hZ, hZP, hZP, hZP]

/-- Checkerboard gauge involution on EVEN tori `T_{2m, 2n}`: swaps `A ↔ D` and `B ↔ C`! -/
def flipChecker {m n : Nat} (σ : EdgeCfg (2 * m) (2 * n)) : EdgeCfg (2 * m) (2 * n) :=
  fun e => if (e.2.1.val + e.2.2.val) % 2 == 1 then !(σ e) else σ e

theorem flipChecker_invol {m n : Nat} (σ : EdgeCfg (2 * m) (2 * n)) :
    flipChecker (flipChecker σ) = σ := by
  funext e; unfold flipChecker
  cases ((e.2.1.val + e.2.2.val) % 2 == 1) <;> cases σ e <;> rfl

theorem finPred_parity_even {k : Nat} (i : Fin (2 * k)) :
    (finPred i).val % 2 = 1 - i.val % 2 := by
  unfold finPred
  by_cases h0 : i.val = 0
  · simp [h0]
    have hk : 0 < 2 * k := Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt
    omega
  · simp [h0]; omega

theorem flipChecker_edge_signs {m n : Nat} (s : Vertex (2 * m) (2 * n)) :
    ((s.1.val + s.2.val) % 2 == 1) = !(((finPred s.1).val + s.2.val) % 2 == 1) ∧
    ((s.1.val + s.2.val) % 2 == 1) = !((s.1.val + (finPred s.2).val) % 2 == 1) := by
  have hx := finPred_parity_even s.1
  have hy := finPred_parity_even s.2
  constructor
  · cases h1 : ((s.1.val + s.2.val) % 2 == 1) <;> cases h2 : (((finPred s.1).val + s.2.val) % 2 == 1) <;>
      simp_all <;> omega
  · cases h1 : ((s.1.val + s.2.val) % 2 == 1) <;> cases h2 : ((s.1.val + (finPred s.2).val) % 2 == 1) <;>
      simp_all <;> omega

theorem flipChecker_valid {m n : Nat} (σ : EdgeCfg (2 * m) (2 * n)) :
    isValid8vx (flipChecker σ) = isValid8vx σ := by
  unfold isValid8vx
  congr 1; funext s
  have ⟨h1, h2⟩ := flipChecker_edge_signs s
  unfold vertexValid flipChecker edgeEast edgeNorth edgeWest edgeSouth
  simp only
  rw [show (((finPred s.1).val + s.2.val) % 2 == 1) = !((s.1.val + s.2.val) % 2 == 1) by
        cases h : ((s.1.val + s.2.val) % 2 == 1) <;> simp_all]
  rw [show ((s.1.val + (finPred s.2).val) % 2 == 1) = !((s.1.val + s.2.val) % 2 == 1) by
        cases h : ((s.1.val + s.2.val) % 2 == 1) <;> simp_all]
  cases ((s.1.val + s.2.val) % 2 == 1) <;>
  cases σ (false, s.1, s.2) <;> cases σ (true, s.1, s.2) <;>
  cases σ (false, finPred s.1, s.2) <;> cases σ (true, s.1, finPred s.2) <;> rfl

def swapAD : VertexPair → VertexPair
  | .A => .D | .D => .A | .B => .C | .C => .B

theorem vpair_flipChecker {m n : Nat} (σ : EdgeCfg (2 * m) (2 * n)) (s : Vertex (2 * m) (2 * n)) :
    vpair (flipChecker σ) s = swapAD (vpair σ s) := by
  have ⟨h1, _⟩ := flipChecker_edge_signs s
  unfold vpair vtype8 localType8 flipChecker edgeEast edgeNorth edgeWest swapAD
  simp only
  rw [show (((finPred s.1).val + s.2.val) % 2 == 1) = !((s.1.val + s.2.val) % 2 == 1) by
        cases h : ((s.1.val + s.2.val) % 2 == 1) <;> simp_all]
  cases ((s.1.val + s.2.val) % 2 == 1) <;>
  cases σ (false, s.1, s.2) <;> cases σ (true, s.1, s.2) <;> cases σ (false, finPred s.1, s.2) <;> rfl

theorem covPairSet_swapAD (m n : Nat) (a b c d : F) (P : VertexPair → Bool)
    (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    covPairSet (2 * m) (2 * n) a b c d P C1 C2 =
    covPairSet (2 * m) (2 * n) d c b a (fun p => P (swapAD p)) C1 C2 := by
  have hW : ∀ σ : EdgeCfg (2 * m) (2 * n), cfgWeight a b c d (flipChecker σ) = cfgWeight d c b a σ := by
    intro σ; unfold cfgWeight rawWeight
    rw [flipChecker_valid]
    cases isValid8vx σ with
    | false => rfl
    | true =>
      apply fprod_congr; intro s _
      rw [vpair_flipChecker]; cases vpair σ s <;> rfl
  have hE : ∀ (C : Vertex (2 * m) (2 * n) → Bool) (σ : EdgeCfg (2 * m) (2 * n)), inPairSetEvent P C (flipChecker σ) = inPairSetEvent (fun p => P (swapAD p)) C σ := by
    intro C σ; unfold inPairSetEvent
    congr 1; funext s; rw [vpair_flipChecker]
  have hZ : ZPart (2 * m) (2 * n) a b c d = ZPart (2 * m) (2 * n) d c b a := by
    unfold ZPart
    rw [← fsum_involution (nodup_allEdgeCfgs _ _) (mem_allEdgeCfgs _ _) flipChecker flipChecker_invol]
    exact fsum_congr (fun σ _ => hW σ)
  have hZP : ∀ C, ZPairSet (2 * m) (2 * n) a b c d P C =
      ZPairSet (2 * m) (2 * n) d c b a (fun p => P (swapAD p)) C := by
    intro C; unfold ZPairSet
    rw [← fsum_involution (nodup_allEdgeCfgs _ _) (mem_allEdgeCfgs _ _) flipChecker flipChecker_invol]
    apply fsum_congr; intro σ _
    rw [hE, hW]
  unfold covPairSet
  rw [hZ, hZP, hZP, hZP]

def swapAC : VertexPair → VertexPair
  | .A => .C | .C => .A | .B => .D | .D => .B

theorem covPairSet_swapAC (m n : Nat) (a b c d : F) (P : VertexPair → Bool)
    (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    covPairSet (2 * m) (2 * n) a b c d P C1 C2 =
    covPairSet (2 * m) (2 * n) c d a b (fun p => P (swapAC p)) C1 C2 := by
  rw [covPairSet_swapAB, covPairSet_swapAD]
  have hfun : (fun p => P (swapAB (swapAD p))) = (fun p => P (swapAC p)) := by
    funext p; cases p <;> rfl
  rw [hfun]

/-- Ferromagnetic GKS on `F_B` (ALL finite tori `T_{m,n}`). -/
theorem ferro_GKS_B (m n : Nat) {a b c d : F} (hF : InFerroA b a d c)
    {P : VertexPair → Bool} (hP : isPosPairSetA (fun p => P (swapAB p))) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ covPairSet m n a b c d P C1 C2 := by
  rw [covPairSet_swapAB]
  exact ferro_GKS_A m n hF hP C1 C2

/-- Ferromagnetic GKS on `F_D` (ALL even tori `T_{2m,2n}`). -/
theorem ferro_GKS_D (m n : Nat) {a b c d : F} (hF : InFerroA d c b a)
    {P : VertexPair → Bool} (hP : isPosPairSetA (fun p => P (swapAD p)))
    (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    fzero ≼ covPairSet (2 * m) (2 * n) a b c d P C1 C2 := by
  rw [covPairSet_swapAD]
  exact ferro_GKS_A (2 * m) (2 * n) hF hP C1 C2

/-- Ferromagnetic GKS on `F_C` (ALL even tori `T_{2m,2n}`). -/
theorem ferro_GKS_C (m n : Nat) {a b c d : F} (hF : InFerroA c d a b)
    {P : VertexPair → Bool} (hP : isPosPairSetA (fun p => P (swapAC p)))
    (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    fzero ≼ covPairSet (2 * m) (2 * n) a b c d P C1 C2 := by
  rw [covPairSet_swapAC]
  exact ferro_GKS_A (2 * m) (2 * n) hF hP C1 C2

/-! ### Trivial-Event & Special-Ray Positive Theorems (`S_even` and `S_all`) -/

/-- If `P` is true on EVERY pair with nonzero weight (or false on all nonzero-weight pairs on some vertex),
    or `P` is identically true / false, then `covPairSet ≥ 0`. -/
theorem covPairSet_of_const_support (m n : Nat) {a b c d : F} (P : VertexPair → Bool)
    (C1 C2 : Vertex m n → Bool)
    (hsupp : (∀ σ, cfgWeight a b c d σ ≠ fzero → inPairSetEvent P C1 σ = true) ∨
             (∀ σ, cfgWeight a b c d σ ≠ fzero → inPairSetEvent P C2 σ = true) ∨
             (∀ σ, cfgWeight a b c d σ ≠ fzero → inPairSetEvent P C1 σ = false) ∨
             (∀ σ, cfgWeight a b c d σ ≠ fzero → inPairSetEvent P C2 σ = false)) :
    fzero ≼ covPairSet m n a b c d P C1 C2 := by
  unfold covPairSet
  rcases hsupp with h1 | h2 | h3 | h4
  · have e1 : ZPairSet m n a b c d P C1 = ZPart m n a b c d := by
      apply fsum_congr; intro σ _
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h1 σ hnz]; simp
    have e12 : ZPairSet m n a b c d P (unionSet C1 C2) = ZPairSet m n a b c d P C2 := by
      apply fsum_congr; intro σ _
      rw [inPairSetEvent_union]
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h1 σ hnz]; simp
    rw [e1, e12, fsub_self]; exact fle_refl fzero
  · have e2 : ZPairSet m n a b c d P C2 = ZPart m n a b c d := by
      apply fsum_congr; intro σ _
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h2 σ hnz]; simp
    have e12 : ZPairSet m n a b c d P (unionSet C1 C2) = ZPairSet m n a b c d P C1 := by
      apply fsum_congr; intro σ _
      rw [inPairSetEvent_union]
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h2 σ hnz]; simp
    rw [e2, e12, fmul_comm (ZPart m n a b c d), fsub_self]; exact fle_refl fzero
  · have e1 : ZPairSet m n a b c d P C1 = fzero := by
      rw [← fsum_zero (allEdgeCfgs m n)]
      apply fsum_congr; intro σ _
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h3 σ hnz]; simp
    have e12 : ZPairSet m n a b c d P (unionSet C1 C2) = fzero := by
      rw [← fsum_zero (allEdgeCfgs m n)]
      apply fsum_congr; intro σ _
      rw [inPairSetEvent_union]
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h3 σ hnz]; simp
    rw [e1, e12, fmul_zero, fzero_mul, fsub_self]; exact fle_refl fzero
  · have e2 : ZPairSet m n a b c d P C2 = fzero := by
      rw [← fsum_zero (allEdgeCfgs m n)]
      apply fsum_congr; intro σ _
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h4 σ hnz]; simp
    have e12 : ZPairSet m n a b c d P (unionSet C1 C2) = fzero := by
      rw [← fsum_zero (allEdgeCfgs m n)]
      apply fsum_congr; intro σ _
      rw [inPairSetEvent_union]
      cases Classical.em (cfgWeight a b c d σ = fzero) with
      | inl hz => rw [hz]; simp
      | inr hnz => rw [h4 σ hnz]; simp
    rw [e2, e12, fmul_zero, fmul_zero, fsub_self]; exact fle_refl fzero

/-- The 11-ray set `S_even` on which ALL Theorem 1.1 inequalities hold on ALL even tori. -/
def InSEven (a b c d : F) : Prop :=
  (fzero ≺ a ∧ a = b ∧ b = c ∧ c = d) ∨
  (fzero ≺ a ∧ b = fzero ∧ c = fzero ∧ d = fzero) ∨
  (a = fzero ∧ fzero ≺ b ∧ c = fzero ∧ d = fzero) ∨
  (a = fzero ∧ b = fzero ∧ fzero ≺ c ∧ d = fzero) ∨
  (a = fzero ∧ b = fzero ∧ c = fzero ∧ fzero ≺ d) ∨
  (fzero ≺ a ∧ a = b ∧ c = fzero ∧ d = fzero) ∨
  (a = fzero ∧ b = fzero ∧ fzero ≺ c ∧ c = d) ∨
  (fzero ≺ a ∧ b = fzero ∧ a = c ∧ d = fzero) ∨
  (fzero ≺ a ∧ b = fzero ∧ c = fzero ∧ a = d) ∨
  (a = fzero ∧ fzero ≺ b ∧ b = c ∧ d = fzero) ∨
  (a = fzero ∧ fzero ≺ b ∧ c = fzero ∧ b = d)

/-- The 4-ray set `S_all` (the non-uniform rays valid on ALL finite tori `T_{m,n}` + uniform). -/
def InSAllNonUniform (a b c d : F) : Prop :=
  (fzero ≺ a ∧ b = fzero ∧ c = fzero ∧ d = fzero) ∨
  (a = fzero ∧ fzero ≺ b ∧ c = fzero ∧ d = fzero) ∨
  (fzero ≺ a ∧ a = b ∧ c = fzero ∧ d = fzero)

/-- Helper: if `P` agrees with `P'` on all pairs with nonzero weight, then `covPairSet P = covPairSet P'`. -/
theorem covPairSet_congr_support (m n : Nat) {a b c d : F} {P P' : VertexPair → Bool}
    (hagree : ∀ p, pairWeight a b c d p ≠ fzero → P p = P' p)
    (C1 C2 : Vertex m n → Bool) :
    covPairSet m n a b c d P C1 C2 = covPairSet m n a b c d P' C1 C2 := by
  have hZP : ∀ C, ZPairSet m n a b c d P C = ZPairSet m n a b c d P' C := by
    intro C; apply fsum_congr; intro σ _
    cases Classical.em (cfgWeight a b c d σ = fzero) with
    | inl hz => rw [hz]; simp
    | inr hnz =>
      have hall : ∀ s ∈ allVertices m n, pairWeight a b c d (vpair σ s) ≠ fzero := by
        intro s hs hzero
        apply hnz
        unfold cfgWeight rawWeight
        cases isValid8vx σ with
        | false => rfl
        | true =>
          exact fprod_zero_of_mem hs _ hzero
      have hev : inPairSetEvent P C σ = inPairSetEvent P' C σ := by
        unfold inPairSetEvent
        have hlist : ∀ l : List (Vertex m n), (∀ s ∈ l, pairWeight a b c d (vpair σ s) ≠ fzero) →
            l.all (fun s => !C s || P (vpair σ s)) = l.all (fun s => !C s || P' (vpair σ s)) := by
          intro l hl; induction l with
          | nil => rfl
          | cons s t ih =>
            simp only [List.all_cons]
            rw [hagree _ (hl s (List.Mem.head _)), ih (fun x hx => hl x (List.Mem.tail _ hx))]
        exact hlist (allVertices m n) hall
      rw [hev]
  unfold covPairSet; rw [hZP, hZP, hZP]

/-- For `(t, 0, 0, 0)` with `t > 0`, EVERY pair-set predicate `P : VertexPair → Bool` has `covPairSet ≥ 0`
    on EVERY finite torus `T_{m,n}`! -/
theorem pureA_all_cov_nonneg (m n : Nat) {t : F} (_ht : fzero ≺ t)
    (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ covPairSet m n t fzero fzero fzero P C1 C2 := by
  cases hPA : P .A with
  | true =>
    have hPeq : covPairSet m n t fzero fzero fzero P C1 C2 =
        covPairSet m n t fzero fzero fzero (fun _ => true) C1 C2 :=
      covPairSet_congr_support m n (fun p hp => by cases p with | A => exact hPA | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    apply covPairSet_of_const_support; left
    intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s _; simp
  | false =>
    have hPeq : covPairSet m n t fzero fzero fzero P C1 C2 =
        covPairSet m n t fzero fzero fzero (fun _ => false) C1 C2 :=
      covPairSet_congr_support m n (fun p hp => by cases p with | A => exact hPA | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    cases Classical.em (∀ s ∈ allVertices m n, C1 s = false) with
    | inl h1 =>
      apply covPairSet_of_const_support; left
      intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s hs; simp [h1 s hs]
    | inr hnot1 =>
      apply covPairSet_of_const_support; right; right; left
      intro σ _; unfold inPairSetEvent
      cases h : (allVertices m n).all (fun s => !C1 s || false) with
      | false => rfl
      | true =>
        rw [List.all_eq_true] at h
        exfalso; apply hnot1; intro s hs
        have := h s hs; cases hC : C1 s <;> simp_all

/-- For `(t, t, 0, 0)` with `t > 0`, EVERY pair-set predicate `P : VertexPair → Bool` has `covPairSet ≥ 0`
    on EVERY finite torus `T_{m,n}`! -/
theorem equalAB_all_cov_nonneg (m n : Nat) {t : F} (ht : fzero ≺ t)
    (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ covPairSet m n t t fzero fzero P C1 C2 := by
  have ht0 := fle_of_lt ht
  have hFA : InFerroA t t fzero fzero :=
    ⟨ht0, ht0, fle_refl fzero, fle_refl fzero, fle_refl t, ht0, ht0,
     by rw [fzero_mul]; exact fmul_nonneg ht0 ht0,
     by simp only [fmul_zero]; exact fle_refl fzero,
     by simp only [fmul_zero]; exact fle_refl fzero⟩
  cases hPA : P .A <;> cases hPB : P .B
  · -- P A = false, P B = false: identically false on support!
    have hPeq := covPairSet_congr_support (F := F) m n (a := t) (b := t) (c := fzero) (d := fzero) (P := P) (P' := fun _ => false)
      (fun p hp => by cases p with | A => exact hPA | B => exact hPB | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    cases Classical.em (∀ s ∈ allVertices m n, C1 s = false) with
    | inl h1 =>
      apply covPairSet_of_const_support; left
      intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s hs; simp [h1 s hs]
    | inr hnot1 =>
      apply covPairSet_of_const_support; right; right; left
      intro σ _; unfold inPairSetEvent
      cases h : (allVertices m n).all (fun s => !C1 s || false) with
      | false => rfl
      | true =>
        rw [List.all_eq_true] at h; exfalso; apply hnot1; intro s hs
        have := h s hs; cases hC : C1 s <;> simp_all
  · -- P A = false, P B = true: agrees with Single B on support!
    have hPeq := covPairSet_congr_support (F := F) m n (a := t) (b := t) (c := fzero) (d := fzero) (P := P) (P' := fun p => p == .B)
      (fun p hp => by cases p with | A => exact hPA | B => exact hPB | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    exact ferro_GKS_B m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
  · -- P A = true, P B = false: agrees with Single A on support!
    have hPeq := covPairSet_congr_support (F := F) m n (a := t) (b := t) (c := fzero) (d := fzero) (P := P) (P' := fun p => p == .A)
      (fun p hp => by cases p with | A => exact hPA | B => exact hPB | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    exact ferro_GKS_A m n hFA (Or.inl rfl) C1 C2
  · -- P A = true, P B = true: identically true on support!
    have hPeq := covPairSet_congr_support (F := F) m n (a := t) (b := t) (c := fzero) (d := fzero) (P := P) (P' := fun _ => true)
      (fun p hp => by cases p with | A => exact hPA | B => exact hPB | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    apply covPairSet_of_const_support; left
    intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s _; simp

/-- For `(t, 0, t, 0)` with `t > 0`, EVERY pair-set predicate `P` has `covPairSet ≥ 0` on EVERY EVEN torus `T_{2m,2n}`! -/
theorem equalAC_even_all_cov_nonneg (m n : Nat) {t : F} (ht : fzero ≺ t)
    (P : VertexPair → Bool) (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    fzero ≼ covPairSet (2 * m) (2 * n) t fzero t fzero P C1 C2 := by
  have ht0 := fle_of_lt ht
  have hFA : InFerroA t fzero t fzero :=
    ⟨ht0, fle_refl fzero, ht0, fle_refl fzero, ht0, fle_refl t, ht0,
     by simp only [fmul_zero]; exact fle_refl fzero,
     by rw [fzero_mul]; exact fmul_nonneg ht0 ht0,
     by simp only [fmul_zero, fzero_mul]; exact fle_refl fzero⟩
  cases hPA : P .A <;> cases hPC : P .C
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := t) (d := fzero) (P := P) (P' := fun _ => false)
      (fun p hp => by cases p with | A => exact hPA | C => exact hPC | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    cases Classical.em (∀ s ∈ allVertices (2 * m) (2 * n), C1 s = false) with
    | inl h1 =>
      apply covPairSet_of_const_support; left
      intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s hs; simp [h1 s hs]
    | inr hnot1 =>
      apply covPairSet_of_const_support; right; right; left
      intro σ _; unfold inPairSetEvent
      cases h : (allVertices (2 * m) (2 * n)).all (fun s => !C1 s || false) with
      | false => rfl
      | true =>
        rw [List.all_eq_true] at h; exfalso; apply hnot1; intro s hs
        have := h s hs; cases hC : C1 s <;> simp_all
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := t) (d := fzero) (P := P) (P' := fun p => p == .C)
      (fun p hp => by cases p with | A => exact hPA | C => exact hPC | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    exact ferro_GKS_C m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := t) (d := fzero) (P := P) (P' := fun p => p == .A)
      (fun p hp => by cases p with | A => exact hPA | C => exact hPC | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inl rfl) C1 C2
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := t) (d := fzero) (P := P) (P' := fun _ => true)
      (fun p hp => by cases p with | A => exact hPA | C => exact hPC | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    apply covPairSet_of_const_support; left
    intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s _; simp

theorem equalAD_even_all_cov_nonneg (m n : Nat) {t : F} (ht : fzero ≺ t)
    (P : VertexPair → Bool) (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    fzero ≼ covPairSet (2 * m) (2 * n) t fzero fzero t P C1 C2 := by
  have ht0 := fle_of_lt ht
  have hFA : InFerroA t fzero fzero t :=
    ⟨ht0, fle_refl fzero, fle_refl fzero, ht0, ht0, ht0, fle_refl t,
     by simp only [fmul_zero, fzero_mul]; exact fle_refl fzero,
     by simp only [fmul_zero, fzero_mul]; exact fle_refl fzero,
     by rw [fzero_mul]; exact fmul_nonneg ht0 ht0⟩
  cases hPA : P .A <;> cases hPD : P .D
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := fzero) (d := t) (P := P) (P' := fun _ => false)
      (fun p hp => by cases p with | A => exact hPA | D => exact hPD | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    cases Classical.em (∀ s ∈ allVertices (2 * m) (2 * n), C1 s = false) with
    | inl h1 =>
      apply covPairSet_of_const_support; left
      intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s hs; simp [h1 s hs]
    | inr hnot1 =>
      apply covPairSet_of_const_support; right; right; left
      intro σ _; unfold inPairSetEvent
      cases h : (allVertices (2 * m) (2 * n)).all (fun s => !C1 s || false) with
      | false => rfl
      | true =>
        rw [List.all_eq_true] at h; exfalso; apply hnot1; intro s hs
        have := h s hs; cases hC : C1 s <;> simp_all
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := fzero) (d := t) (P := P) (P' := fun p => p == .D)
      (fun p hp => by cases p with | A => exact hPA | D => exact hPD | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    exact ferro_GKS_D m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := fzero) (d := t) (P := P) (P' := fun p => p == .A)
      (fun p hp => by cases p with | A => exact hPA | D => exact hPD | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inl rfl) C1 C2
  · have hPeq := covPairSet_congr_support (F := F) (2 * m) (2 * n) (a := t) (b := fzero) (c := fzero) (d := t) (P := P) (P' := fun _ => true)
      (fun p hp => by cases p with | A => exact hPA | D => exact hPD | _ => exact absurd rfl hp) C1 C2
    rw [hPeq]
    apply covPairSet_of_const_support; left
    intro σ _; unfold inPairSetEvent; rw [List.all_eq_true]; intro s _; simp

/-- **Positive Half of Main Theorem (`all_ineq_hold_on_S_even`)**:
    For EVERY `(a,b,c,d) ∈ S_even`, EVERY even torus `T_{2m,2n}`, EVERY `η, ν`, and EVERY `C1, C2 ⊆ V`,
    BOTH the single-pair and two-pair GKS inequalities hold unconditionally! -/
theorem all_ineq_hold_on_S_even (m n : Nat) {a b c d : F} (hS : InSEven a b c d)
    (η ν : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool) :
    fzero ≼ covSingle (2 * m) (2 * n) a b c d η C1 C2 ∧
    fzero ≼ covDouble (2 * m) (2 * n) a b c d η ν C1 C2 := by
  rw [covSingle_eq_covPairSet, covDouble_eq_covPairSet]
  have hboth : ∀ P : VertexPair → Bool,
      (P = (fun p => p == pairOf η) ∨ P = (fun p => p == pairOf η || p == pairOf ν)) →
      fzero ≼ covPairSet (2 * m) (2 * n) a b c d P C1 C2 := by
    intro P hP
    rcases hS with ⟨ht, rfl, rfl, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩ | ⟨rfl, ht, rfl, rfl⟩ |
                   ⟨rfl, rfl, ht, rfl⟩ | ⟨rfl, rfl, rfl, ht⟩ | ⟨ht, rfl, rfl, rfl⟩ |
                   ⟨rfl, rfl, ht, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩ |
                   ⟨rfl, ht, rfl, rfl⟩ | ⟨rfl, ht, rfl, rfl⟩
    · -- Uniform (a,a,a,a): in F_A ∩ F_B ∩ F_C ∩ F_D!
      have ht0 := fle_of_lt ht
      have hFA : InFerroA a a a a :=
        ⟨ht0, ht0, ht0, ht0, fle_refl a, fle_refl a, fle_refl a,
         fle_refl _, fle_refl _, fle_refl _⟩
      rcases hP with rfl | rfl
      · cases pairOf η with
        | A => exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inl rfl) C1 C2
        | B => exact ferro_GKS_B (2 * m) (2 * n) hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
        | C => exact ferro_GKS_C m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
        | D => exact ferro_GKS_D m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
      · cases pairOf η <;> cases pairOf ν
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inr (Or.inl (by funext p; cases p <;> rfl))) C1 C2
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inl (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inr (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inr (Or.inl (by funext p; cases p <;> rfl))) C1 C2
        · exact ferro_GKS_B (2 * m) (2 * n) hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
        · exact ferro_GKS_B (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inr (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_B (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inl (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inl (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_B (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inr (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_C m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
        · exact ferro_GKS_C m n hFA (Or.inr (Or.inl (by funext p; cases p <;> rfl))) C1 C2
        · exact ferro_GKS_A (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inr (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_B (2 * m) (2 * n) hFA (Or.inr (Or.inr (Or.inl (by funext p; cases p <;> rfl)))) C1 C2
        · exact ferro_GKS_C m n hFA (Or.inr (Or.inl (by funext p; cases p <;> rfl))) C1 C2
        · exact ferro_GKS_D m n hFA (Or.inl (by funext p; cases p <;> rfl)) C1 C2
    · exact pureA_all_cov_nonneg (2 * m) (2 * n) ht P C1 C2
    · rw [covPairSet_swapAB]; exact pureA_all_cov_nonneg (2 * m) (2 * n) ht _ C1 C2
    · rw [covPairSet_swapAC]; exact pureA_all_cov_nonneg (2 * m) (2 * n) ht _ C1 C2
    · rw [covPairSet_swapAD]; exact pureA_all_cov_nonneg (2 * m) (2 * n) ht _ C1 C2
    · exact equalAB_all_cov_nonneg (2 * m) (2 * n) ht P C1 C2
    · rw [covPairSet_swapAC]; exact equalAB_all_cov_nonneg (2 * m) (2 * n) ht _ C1 C2
    · exact equalAC_even_all_cov_nonneg m n ht P C1 C2
    · exact equalAD_even_all_cov_nonneg m n ht P C1 C2
    · rw [covPairSet_swapAB]; exact equalAD_even_all_cov_nonneg m n ht _ C1 C2
    · rw [covPairSet_swapAB]; exact equalAC_even_all_cov_nonneg m n ht _ C1 C2
  exact ⟨hboth _ (Or.inl rfl), hboth _ (Or.inr rfl)⟩

/-- On ALL finite tori `T_{m,n}` (even or odd), all three non-uniform rays in `S_all`
    satisfy BOTH single-pair and two-pair GKS inequalities unconditionally! -/
theorem all_ineq_hold_on_S_all_nonuniform (m n : Nat) {a b c d : F} (hS : InSAllNonUniform a b c d)
    (η ν : VertexType8) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ covSingle m n a b c d η C1 C2 ∧
    fzero ≼ covDouble m n a b c d η ν C1 C2 := by
  rw [covSingle_eq_covPairSet, covDouble_eq_covPairSet]
  have hboth : ∀ P : VertexPair → Bool, fzero ≼ covPairSet m n a b c d P C1 C2 := by
    intro P
    rcases hS with ⟨ht, rfl, rfl, rfl⟩ | ⟨rfl, ht, rfl, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩
    · exact pureA_all_cov_nonneg m n ht P C1 C2
    · rw [covPairSet_swapAB]; exact pureA_all_cov_nonneg m n ht _ C1 C2
    · exact equalAB_all_cov_nonneg m n ht P C1 C2
  exact ⟨hboth _, hboth _⟩

/-- **Exact Necessary and Sufficient Condition for the Uniform 8-Vertex Model on Arbitrary Tori `T_{m,n}`**:
    For uniform weights `(t,t,t,t)` (`t > 0`) on ANY finite torus `T_{m,n}` (even or odd!),
    `covSingle m n t t t t η C1 C2 ≥ 0` holds **if and only if**
    `(∀ σ ∈ Ω_8vx, ¬inSingleEvent η C1 σ) ∨ (∀ σ ∈ Ω_8vx, ¬inSingleEvent η C2 σ) ∨ (∃ τ ∈ Ω_8vx, inSingleEvent η (C1 ∪ C2) τ)`! -/
theorem uniform_exact_iff_arbitrary_torus (m n : Nat) {t : F} (ht : fzero ≺ t)
    (η : VertexType8) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ covSingle m n t t t t η C1 C2 ↔
      ((∀ σ, isValid8vx σ = true → inSingleEvent η C1 σ = false) ∨
       (∀ σ, isValid8vx σ = true → inSingleEvent η C2 σ = false) ∨
       (∃ τ, isValid8vx τ = true ∧ inSingleEvent η (unionSet C1 C2) τ = true)) := by
  rw [covSingle_eq_covPairSet]
  have hwt_const : ∀ σ : EdgeCfg m n, isValid8vx σ = true → cfgWeight t t t t σ = fpow t (allVertices m n).length := by
    intro σ hσ; unfold cfgWeight rawWeight
    simp only [hσ, ite_true]
    have h1 : fprod (allVertices m n) (fun s => pairWeight t t t t (vpair σ s)) =
              fprod (allVertices m n) (fun _ => t) :=
      fprod_congr (fun s _ => by cases vpair σ s <;> rfl)
    rw [h1, fprod_const]
  have htpow_pos : fzero ≺ fpow t (allVertices m n).length := fpow_pos ht _
  constructor
  · intro hcov
    apply Classical.byContradiction; intro hnone
    -- Neither C1 nor C2 is empty, yet C1 ∪ C2 is empty!
    have h1 : ∃ σ1, isValid8vx σ1 = true ∧ inSingleEvent η C1 σ1 = true := by
      apply Classical.byContradiction; intro hno
      apply hnone; left; intro σ hσ
      cases hv : inSingleEvent η C1 σ with
      | false => rfl
      | true => exact absurd ⟨σ, hσ, hv⟩ hno
    have h2 : ∃ σ2, isValid8vx σ2 = true ∧ inSingleEvent η C2 σ2 = true := by
      apply Classical.byContradiction; intro hno
      apply hnone; right; left; intro σ hσ
      cases hv : inSingleEvent η C2 σ with
      | false => rfl
      | true => exact absurd ⟨σ, hσ, hv⟩ hno
    have h12 : ∀ τ, isValid8vx τ = true → inSingleEvent η (unionSet C1 C2) τ = false := by
      intro τ hτ
      cases hv : inSingleEvent η (unionSet C1 C2) τ with
      | false => rfl
      | true => exact absurd (Or.inr (Or.inr ⟨τ, hτ, hv⟩)) hnone
    rcases h1 with ⟨σ1, hσ1v, hσ1e⟩
    rcases h2 with ⟨σ2, hσ2v, hσ2e⟩
    have hZ12_zero : ZPairSet m n t t t t (fun p => p == pairOf η) (unionSet C1 C2) = fzero := by
      rw [← fsum_zero (allEdgeCfgs m n)]
      apply fsum_congr; intro σ _
      cases hv : isValid8vx σ with
      | false => unfold cfgWeight; rw [hv]; simp
      | true =>
        have hf := h12 σ hv
        rw [inSingleEvent_eq_pairSet] at hf
        rw [hf]; simp
    have hZ1_pos : fzero ≺ ZPairSet m n t t t t (fun p => p == pairOf η) C1 := by
      apply flt_of_lt_of_le htpow_pos
      have hge := fsum_ge_term (mem_allEdgeCfgs m n σ1)
        (fun σ => if inPairSetEvent (fun p => p == pairOf η) C1 σ then cfgWeight t t t t σ else fzero)
        (fun σ _ => by
          cases inPairSetEvent _ _ σ with
          | false => exact fle_refl fzero
          | true =>
            unfold cfgWeight
            cases hv : isValid8vx σ with
            | false => exact fle_refl fzero
            | true =>
              have := hwt_const σ hv
              unfold cfgWeight at this; simp only [hv, ite_true] at this
              simp only [this]; exact fle_of_lt htpow_pos)
      rw [inSingleEvent_eq_pairSet] at hσ1e
      simp only [hσ1e, ite_true, hwt_const σ1 hσ1v] at hge
      exact hge
    have hZ2_pos : fzero ≺ ZPairSet m n t t t t (fun p => p == pairOf η) C2 := by
      apply flt_of_lt_of_le htpow_pos
      have hge := fsum_ge_term (mem_allEdgeCfgs m n σ2)
        (fun σ => if inPairSetEvent (fun p => p == pairOf η) C2 σ then cfgWeight t t t t σ else fzero)
        (fun σ _ => by
          cases inPairSetEvent _ _ σ with
          | false => exact fle_refl fzero
          | true =>
            unfold cfgWeight
            cases hv : isValid8vx σ with
            | false => exact fle_refl fzero
            | true =>
              have := hwt_const σ hv
              unfold cfgWeight at this; simp only [hv, ite_true] at this
              simp only [this]; exact fle_of_lt htpow_pos)
      rw [inSingleEvent_eq_pairSet] at hσ2e
      simp only [hσ2e, ite_true, hwt_const σ2 hσ2v] at hge
      exact hge
    unfold covPairSet at hcov
    rw [hZ12_zero, fmul_zero, fsub_nonneg] at hcov
    exact (flt_iff.mp (fmul_pos hZ1_pos hZ2_pos)).2 hcov
  · intro hcases
    rcases hcases with h1 | h2 | ⟨τ, hτv, hτe⟩
    · apply covPairSet_of_const_support; right; right; left
      intro σ hnz
      have hv : isValid8vx σ = true := by
        cases hv0 : isValid8vx σ with
        | true => rfl
        | false => unfold cfgWeight at hnz; rw [hv0] at hnz; exact absurd rfl hnz
      rw [← inSingleEvent_eq_pairSet]; exact h1 σ hv
    · apply covPairSet_of_const_support; right; right; right
      intro σ hnz
      have hv : isValid8vx σ = true := by
        cases hv0 : isValid8vx σ with
        | true => rfl
        | false => unfold cfgWeight at hnz; rw [hv0] at hnz; exact absurd rfl hnz
      rw [← inSingleEvent_eq_pairSet]; exact h2 σ hv
    · -- Translate by τ ∈ Ω_8vx! Since τ_s = pairOf η on C1 ∪ C2, (σ ⊞ τ)_s = A iff σ_s = pairOf η!
      rw [inSingleEvent_eq_pairSet] at hτe
      have hτ_on : ∀ s, (C1 s || C2 s) = true → vpair τ s = pairOf η := by
        intro s hs
        unfold inPairSetEvent unionSet at hτe
        rw [List.all_eq_true] at hτe
        have h1 := hτe s (mem_allVertices m n s)
        rw [hs] at h1; simp at h1; exact h1
      have hbij_Z : ∀ C, (∀ s, C s = true → vpair τ s = pairOf η) →
          ZPairSet m n t t t t (fun p => p == pairOf η) C =
          ZPairSet m n t t t t (fun p => p == .A) C := by
        intro C hC; unfold ZPairSet
        rw [← fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n)
              (fun σ => xorCfg σ τ) (xorCfg_invol τ)]
        apply fsum_congr; intro σ _
        have hv_eq : isValid8vx (xorCfg σ τ) = isValid8vx σ := by
          cases hv : isValid8vx σ with
          | true => exact xorCfg_valid hv hτv
          | false =>
            cases hv2 : isValid8vx (xorCfg σ τ) with
            | false => rfl
            | true =>
              have hb := xorCfg_valid hv2 hτv; rw [xorCfg_invol, hv] at hb; cases hb
        have hev_eq : inPairSetEvent (fun p => p == pairOf η) C (xorCfg σ τ) =
                      inPairSetEvent (fun p => p == .A) C σ := by
          unfold inPairSetEvent; congr 1; funext s
          cases hCs : C s with
          | false => rfl
          | true =>
            simp only [Bool.not_true, Bool.false_or]
            rw [vpair_xorCfg, hC s hCs]
            cases vpair σ s <;> cases pairOf η <;> rfl
        rw [hev_eq]
        cases hv : isValid8vx σ with
        | false => unfold cfgWeight; rw [hv_eq, hv]; simp
        | true =>
          have hwt1 := hwt_const (xorCfg σ τ) (hv_eq.trans hv)
          have hwt2 := hwt_const σ hv
          rw [hwt1, hwt2]
      unfold covPairSet
      rw [hbij_Z (unionSet C1 C2) (fun s hs => hτ_on s hs),
          hbij_Z C1 (fun s hs => hτ_on s (by simp [hs])),
          hbij_Z C2 (fun s hs => hτ_on s (by simp [hs]))]
      have ht0 := fle_of_lt ht
      have hFA : InFerroA t t t t :=
        ⟨ht0, ht0, ht0, ht0, fle_refl t, fle_refl t, fle_refl t,
         fle_refl _, fle_refl _, fle_refl _⟩
      exact ferro_GKS_A m n hFA (Or.inl rfl) C1 C2

end UniversalGKS


/-! ## Section 4: Exact `2 × n` Transfer Matrix Engine & Counterexample Families -/

section TransferMatrix2xn
variable {F : Type} [AOF F]

/-- General `fsum` factorization over `allBoolFuns (l1 ++ l2)` for disjoint `Nodup` lists. -/
theorem fsum_allBoolFuns_append {α : Type} [DecidableEq α]
    (l1 l2 : List α) (hdisj : ∀ x ∈ l1, x ∉ l2) (G : (α → Bool) → F) :
    fsum (allBoolFuns (l1 ++ l2)) G =
    fsum (allBoolFuns l2) (fun f2 =>
      fsum (allBoolFuns l1) (fun f1 => G (fun x => if x ∈ l1 then f1 x else f2 x))) := by
  induction l1 generalizing G with
  | nil =>
    simp only [List.nil_append, allBoolFuns, fsum_cons, fsum_nil, fadd_zero, List.not_mem_nil,
               ite_false]
  | cons a t ih =>
    have hdisj_t : ∀ x ∈ t, x ∉ l2 := fun x hx => hdisj x (List.Mem.tail _ hx)
    simp only [List.cons_append, allBoolFuns, fsum_append, fsum_map]
    rw [ih hdisj_t, ih hdisj_t, ← fsum_add]
    apply fsum_congr; intro f2 _
    congr 1
    · apply fsum_congr; intro f1 _
      apply congrArg G; funext x
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxt : x ∈ t <;> simp [hxa, hxt]
    · apply fsum_congr; intro f1 _
      apply congrArg G; funext x
      by_cases hxa : x = a
      · subst hxa; simp
      · by_cases hxt : x ∈ t <;> simp [hxa, hxt]

/-- Product-of-sums identity for `allBoolFuns`:
    `∑_{h ∈ allBoolFuns l} ∏_{x ∈ l} g x (h x) = ∏_{x ∈ l} (g x false + g x true)`. -/
theorem fsum_fprod_allBoolFuns {α : Type} [DecidableEq α]
    (l : List α) (hnd : l.Nodup) (g : α → Bool → F) :
    fsum (allBoolFuns l) (fun h => fprod l (fun x => g x (h x))) =
    fprod l (fun x => g x false ⊞ g x true) := by
  induction l with
  | nil => simp [allBoolFuns, fsum_cons, fsum_nil, fprod_nil, fadd_zero]
  | cons a t ih =>
    rw [List.nodup_cons] at hnd
    simp only [allBoolFuns, fsum_append, fsum_map, fprod_cons]
    have h0 : fsum (allBoolFuns t) (fun f =>
        g a false ⊠ fprod t (fun x => g x (if x = a then false else f x))) =
        g a false ⊠ fsum (allBoolFuns t) (fun f => fprod t (fun x => g x (f x))) := by
      rw [fsum_mul_left]; apply fsum_congr; intro f _; congr 1
      apply fprod_congr; intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx); simp [hxa]
    have h1 : fsum (allBoolFuns t) (fun f =>
        g a true ⊠ fprod t (fun x => g x (if x = a then true else f x))) =
        g a true ⊠ fsum (allBoolFuns t) (fun f => fprod t (fun x => g x (f x))) := by
      rw [fsum_mul_left]; apply fsum_congr; intro f _; congr 1
      apply fprod_congr; intro x hx
      have hxa : x ≠ a := fun h => hnd.1 (h ▸ hx); simp [hxa]
    simp only [ite_true]
    rw [h0, h1, ← fright_distrib, ih hnd.2]

/-- General sum invariance under any bijection between two `Nodup` complete lists. -/
theorem fsum_bij {α β : Type} {la : List α} {lb : List β}
    (hnda : la.Nodup) (hndb : lb.Nodup)
    (hcompa : ∀ a, a ∈ la) (hcompb : ∀ b, b ∈ lb)
    (toB : α → β) (toA : β → α)
    (hleft : ∀ a, toA (toB a) = a) (hright : ∀ b, toB (toA b) = b)
    (g : β → F) :
    fsum la (fun a => g (toB a)) = fsum lb g := by
  rw [← fsum_map]
  apply fsum_perm
  have hnd' : (la.map toB).Nodup :=
    nodup_map_on hnda (fun x _ y _ h => by have := congrArg toA h; rw [hleft, hleft] at this; exact this)
  exact (List.perm_ext_iff_of_nodup hnd' hndb).mpr (fun b => by
    constructor
    · intro _; exact hcompb b
    · intro _; exact List.mem_map.mpr ⟨toA b, hcompa (toA b), hright b⟩)

/-- A `2 × 2` symmetric circulant matrix `[[d, o], [o, d]]` represented by `(d, o)`. -/
structure Sym2 (F : Type) where
  diag : F
  off : F

def sym2One : Sym2 F := ⟨fone, fzero⟩

def sym2Mul (M N : Sym2 F) : Sym2 F :=
  ⟨(M.diag ⊠ N.diag) ⊞ (M.off ⊠ N.off),
   (M.diag ⊠ N.off) ⊞ (M.off ⊠ N.diag)⟩

def sym2Prod (l : List (Sym2 F)) : Sym2 F :=
  l.foldr sym2Mul sym2One

theorem sym2Mul_plus (M N : Sym2 F) :
    (sym2Mul M N).diag ⊞ (sym2Mul M N).off = (M.diag ⊞ M.off) ⊠ (N.diag ⊞ N.off) := by
  unfold sym2Mul
  rw [fright_distrib, fleft_distrib, fleft_distrib]
  rw [fadd_assoc (M.diag ⊠ N.diag), ← fadd_assoc (M.off ⊠ N.off),
      fadd_comm (M.off ⊠ N.off) (M.diag ⊠ N.off),
      fadd_assoc (M.diag ⊠ N.off), ← fadd_assoc (M.diag ⊠ N.diag)]
  apply congrArg (fun x => (M.diag ⊠ N.diag ⊞ M.diag ⊠ N.off) ⊞ x)
  rw [fadd_comm]

theorem sym2Mul_minus (M N : Sym2 F) :
    (sym2Mul M N).diag ⊟ (sym2Mul M N).off = (M.diag ⊟ M.off) ⊠ (N.diag ⊟ N.off) := by
  unfold sym2Mul fsub
  simp only [fleft_distrib, fright_distrib, fneg_add, fmul_neg, fneg_mul, fneg_neg]
  rw [fadd_assoc (M.diag ⊠ N.diag), ← fadd_assoc (M.off ⊠ N.off),
      fadd_comm (M.off ⊠ N.off) (fneg (M.diag ⊠ N.off)),
      fadd_assoc (fneg (M.diag ⊠ N.off)),
      fadd_comm (M.off ⊠ N.off) (fneg (M.off ⊠ N.diag)),
      ← fadd_assoc (fneg (M.diag ⊠ N.off)),
      fadd_comm (fneg (M.diag ⊠ N.off)) (fneg (M.off ⊠ N.diag)),
      fadd_assoc (fneg (M.off ⊠ N.diag)), ← fadd_assoc]

theorem sym2Prod_plus (l : List (Sym2 F)) :
    (sym2Prod l).diag ⊞ (sym2Prod l).off = fprod l (fun M => M.diag ⊞ M.off) := by
  induction l with
  | nil => simp [sym2Prod, sym2One, fprod_nil, fadd_zero]
  | cons M t ih =>
    unfold sym2Prod at ih ⊢
    rw [List.foldr_cons, fprod_cons, sym2Mul_plus, ih]

theorem sym2Prod_minus (l : List (Sym2 F)) :
    (sym2Prod l).diag ⊟ (sym2Prod l).off = fprod l (fun M => M.diag ⊟ M.off) := by
  induction l with
  | nil => simp [sym2Prod, sym2One, fprod_nil, fsub_zero]
  | cons M t ih =>
    unfold sym2Prod at ih ⊢
    rw [List.foldr_cons, fprod_cons, sym2Mul_minus, ih]

/-- Exact trace identity: `2 · diag(∏ M_i) = ∏ (d_i + o_i) + ∏ (d_i - o_i)`! -/
theorem sym2Prod_trace (l : List (Sym2 F)) :
    (sym2Prod l).diag ⊞ (sym2Prod l).diag =
    fprod l (fun M => M.diag ⊞ M.off) ⊞ fprod l (fun M => M.diag ⊟ M.off) := by
  rw [← sym2Prod_plus, ← sym2Prod_minus, wh_add_sub]

/-- Row constraints on the `2 × n` torus (at row `y`, vertices `(0, y)` and `(1, y)`). -/
inductive RowSpec where
  | free
  | leftIs (P : VertexPair → Bool)
  | rightIs (P : VertexPair → Bool)
  | bothIn (P : VertexPair → Bool)

def rowSpecAllows (spec : RowSpec) (p0 p1 : VertexPair) : Bool :=
  match spec with
  | .free => true
  | .leftIs P => P p0
  | .rightIs P => P p1
  | .bothIn P => P p0 && P p1

/-- Single-row transfer matrix entry `T(b, t)` on `m = 2`:
    sum over horizontal spins `(h0, h1) ∈ Bool × Bool` of valid row weight under `spec`.
    Here `b = (b0, b1)` are the South vertical edges, `t = (t0, t1)` are the North vertical edges. -/
def rowEntry (a b c d : F) (spec : RowSpec) (bot top : Bool × Bool) : F :=
  let evalH (h0 h1 : Bool) : F :=
    let v0 := !(xor (xor h0 top.1) (xor h1 bot.1))
    let v1 := !(xor (xor h1 top.2) (xor h0 bot.2))
    let p0 := pairOf (localType8 h0 top.1 h1 bot.1)
    let p1 := pairOf (localType8 h1 top.2 h0 bot.2)
    if v0 && v1 && rowSpecAllows spec p0 p1 then
      pairWeight a b c d p0 ⊠ pairWeight a b c d p1
    else fzero
  (evalH false false ⊞ evalH false true) ⊞ (evalH true false ⊞ evalH true true)

/-- Exact even-block and odd-block `Sym2` matrices for any `RowSpec`! -/
def rowEvenSym2 (a b c d : F) (spec : RowSpec) : Sym2 F :=
  ⟨rowEntry a b c d spec (false, false) (false, false),
   rowEntry a b c d spec (false, false) (true, true)⟩

def rowOddSym2 (a b c d : F) (spec : RowSpec) : Sym2 F :=
  ⟨rowEntry a b c d spec (false, true) (false, true),
   rowEntry a b c d spec (false, true) (true, false)⟩

theorem rowEntry_block_structure (a b c d : F) (spec : RowSpec) (bot top : Bool × Bool) :
    rowEntry a b c d spec bot top =
    match bot, top with
    | (false, false), (false, false) => (rowEvenSym2 a b c d spec).diag
    | (true,  true),  (true,  true)  => (rowEvenSym2 a b c d spec).diag
    | (false, false), (true,  true)  => (rowEvenSym2 a b c d spec).off
    | (true,  true),  (false, false) => (rowEvenSym2 a b c d spec).off
    | (false, true),  (false, true)  => (rowOddSym2 a b c d spec).diag
    | (true,  false), (true,  false) => (rowOddSym2 a b c d spec).diag
    | (false, true),  (true,  false) => (rowOddSym2 a b c d spec).off
    | (true,  false), (false, true)  => (rowOddSym2 a b c d spec).off
    | _, _ => fzero := by
  cases bot with | mk b0 b1 =>
  cases top with | mk t0 t1 =>
  cases b0 <;> cases b1 <;> cases t0 <;> cases t1
  all_goals (unfold rowEvenSym2 rowOddSym2; dsimp only)
  all_goals try rfl
  all_goals
    unfold rowEntry; dsimp only
    simp only [localType8, pairOf, pairWeight, Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true,
               Bool.false_and, Bool.true_and, Bool.false_eq_true, ite_false, fadd_zero, fzero_add]
  all_goals try rfl
  · -- (T,F) -> (F,T) vs (F,T) -> (T,F)
    rw [fadd_comm]
  · -- (T,F) -> (T,F) vs (F,T) -> (F,T)
    cases spec with
    | free => simp [rowSpecAllows, fmul_comm]
    | leftIs P => cases P .A <;> cases P .B <;> simp [rowSpecAllows, fadd_comm, fmul_comm]
    | rightIs P => cases P .A <;> cases P .B <;> simp [rowSpecAllows, fadd_comm, fmul_comm]
    | bothIn P => cases P .A <;> cases P .B <;> simp [rowSpecAllows, fadd_comm, fmul_comm]
  · -- (T,T) -> (F,F) vs (F,F) -> (T,T)
    cases spec with
    | free => simp [rowSpecAllows, fmul_comm]
    | leftIs P => cases P .C <;> cases P .D <;> simp [rowSpecAllows, fadd_comm, fmul_comm]
    | rightIs P => cases P .C <;> cases P .D <;> simp [rowSpecAllows, fadd_comm, fmul_comm]
    | bothIn P => cases P .C <;> cases P .D <;> simp [rowSpecAllows, fadd_comm, fmul_comm]
  · -- (T,T) -> (T,T) vs (F,F) -> (F,F)
    rw [fadd_comm]

/-- Matrix multiplication of `4 × 4` block-circulant transfer matrices over `Bool × Bool`. -/
def allBoolPairs : List (Bool × Bool) :=
  [(false, false), (false, true), (true, false), (true, true)]

def matMul4 (M N : (Bool × Bool) → (Bool × Bool) → F) (s t : Bool × Bool) : F :=
  fsum allBoolPairs (fun u => M s u ⊠ N u t)

def matId4 (s t : Bool × Bool) : F := if s == t then fone else fzero

def matTrace4 (M : (Bool × Bool) → (Bool × Bool) → F) : F :=
  (M (false, false) (false, false) ⊞ M (false, true) (false, true)) ⊞
  (M (true,  false) (true,  false) ⊞ M (true,  true) (true,  true))

def blockMat4 (E O : Sym2 F) (s t : Bool × Bool) : F :=
  match s, t with
  | (false, false), (false, false) => E.diag
  | (true,  true),  (true,  true)  => E.diag
  | (false, false), (true,  true)  => E.off
  | (true,  true),  (false, false) => E.off
  | (false, true),  (false, true)  => O.diag
  | (true,  false), (true,  false) => O.diag
  | (false, true),  (true,  false) => O.off
  | (true,  false), (false, true)  => O.off
  | _, _ => fzero

theorem matMul4_blockMat4 (E1 O1 E2 O2 : Sym2 F) :
    matMul4 (blockMat4 E1 O1) (blockMat4 E2 O2) =
    blockMat4 (sym2Mul E1 E2) (sym2Mul O1 O2) := by
  funext s t
  cases s with | mk s0 s1 =>
  cases t with | mk t0 t1 =>
  cases s0 <;> cases s1 <;> cases t0 <;> cases t1 <;>
    simp [matMul4, allBoolPairs, fsum_cons, fsum_nil, blockMat4, sym2Mul, fmul_zero, fzero_mul, fadd_zero, fadd_comm]

theorem matTrace4_blockMat4 (E O : Sym2 F) :
    matTrace4 (blockMat4 E O) = (E.diag ⊞ E.diag) ⊞ (O.diag ⊞ O.diag) := by
  unfold matTrace4 blockMat4
  rw [fadd_assoc E.diag, ← fadd_assoc O.diag O.diag E.diag,
      fadd_comm (O.diag ⊞ O.diag) E.diag, ← fadd_assoc]

theorem blockMat4_one : blockMat4 (sym2One (F := F)) sym2One = matId4 := by
  funext s t
  cases s with | mk s0 s1 =>
  cases t with | mk t0 t1 =>
  cases s0 <;> cases s1 <;> cases t0 <;> cases t1 <;> rfl

/-- Exact `2 × n` row-constraint partition sum:
    for ANY `n ≥ 1` and ANY row constraints `specs : Fin n → RowSpec`,
    the exact partition sum over `allEdgeCfgs 2 n` equals
    `∏ (E_y.diag + E_y.off) + ∏ (E_y.diag - E_y.off) + ∏ (O_y.diag + O_y.off) + ∏ (O_y.diag - O_y.off)`! -/
def ZRowSpecs (n : Nat) (a b c d : F) (specs : Fin n → RowSpec) : F :=
  fsum (allEdgeCfgs 2 n) (fun σ =>
    if isValid8vx σ && (allFin n).all (fun y =>
      rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y)))
    then rawWeight a b c d σ else fzero)

/-- Open-chain sum of `k` rows over `k - 1` internal vertical slices. -/
private def matProdList (ms : List ((Bool × Bool) → (Bool × Bool) → F)) :
    (Bool × Bool) → (Bool × Bool) → F :=
  ms.foldr matMul4 matId4

private theorem matProdList_blockMat4 (es : List (Sym2 F × Sym2 F)) :
    matProdList (es.map (fun p => blockMat4 p.1 p.2)) =
    blockMat4 (sym2Prod (es.map Prod.fst)) (sym2Prod (es.map Prod.snd)) := by
  induction es with
  | nil => exact blockMat4_one.symm
  | cons p t ih =>
    simp only [List.map_cons, matProdList, List.foldr_cons, sym2Prod] at ih ⊢
    rw [ih, matMul4_blockMat4]

/-- Sum over `v : Fin k → Bool × Bool` of an open chain `∏_{i < k} M_i(v_{i-1}, v_i)`
    with fixed bottom boundary `b0` and fixed top boundary `v_{k-1} = top` equals `(M_0 * ... * M_{k-1})(b0, top)`! -/


private def allFinPairs : (k : Nat) → List (Fin k → Bool × Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    (allFinPairs k).flatMap (fun f =>
      allBoolPairs.map (fun p i =>
        if h : i.val < k then f ⟨i.val, h⟩ else p))

private theorem mem_allFinPairs : ∀ (k : Nat) (f : Fin k → Bool × Bool), f ∈ allFinPairs k
  | 0, f => by
    have hf : f = (fun i => Fin.elim0 i) := funext (fun i => Fin.elim0 i)
    rw [hf]; exact List.Mem.head _
  | k + 1, f => by
    unfold allFinPairs
    let f' : Fin k → Bool × Bool := fun i => f ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    refine List.mem_flatMap.mpr ⟨f', mem_allFinPairs k f', ?_⟩
    refine List.mem_map.mpr ⟨f ⟨k, Nat.lt_succ_self k⟩, ?_, ?_⟩
    · cases f ⟨k, Nat.lt_succ_self k⟩ with | mk x y => cases x <;> cases y <;> simp [allBoolPairs]
    · funext i
      by_cases h : i.val < k
      · simp [h, f']
      · have hik : i = ⟨k, Nat.lt_succ_self k⟩ := Fin.ext (Nat.eq_of_le_of_lt_succ (Nat.le_of_not_lt h) i.isLt)
        simp [hik]

private theorem nodup_allFinPairs : ∀ k : Nat, (allFinPairs k).Nodup
  | 0 => List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
  | k + 1 => by
    unfold allFinPairs
    have ih := nodup_allFinPairs k
    have hndp : allBoolPairs.Nodup := by decide
    -- flatMap of disjoint injective maps over Nodup list
    have hfm : ∀ l : List (Fin k → Bool × Bool), l.Nodup →
        (l.flatMap (fun f => allBoolPairs.map (fun p (i : Fin (k + 1)) =>
          if h : i.val < k then f ⟨i.val, h⟩ else p))).Nodup := by
      intro l hl; induction l with
      | nil => exact List.nodup_nil
      | cons f fs ihfs =>
        rw [List.nodup_cons] at hl
        rw [List.flatMap_cons, List.nodup_append]
        refine ⟨nodup_map_on hndp (fun p1 _ p2 _ heq => by
          have hv := congrFun heq ⟨k, Nat.lt_succ_self k⟩
          simp at hv; exact hv), ihfs hl.2, ?_⟩
        intro g1 hg1 g2 hg2 heq; subst heq
        rcases List.mem_map.mp hg1 with ⟨p1, _, rfl⟩
        rcases List.mem_flatMap.mp hg2 with ⟨f2, hf2, hg2'⟩
        rcases List.mem_map.mp hg2' with ⟨p2, _, heq2⟩
        have hf_eq : f2 = f := by
          funext j
          have hv := congrFun heq2 ⟨j.val, Nat.lt_succ_of_lt j.isLt⟩
          simp [j.isLt] at hv; exact hv
        exact hl.1 (hf_eq ▸ hf2)
    exact hfm (allFinPairs k) ih

private theorem allFin_succ_eq_append (k : Nat) :
    allFin (k + 1) = (allFin k).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨k, Nat.lt_succ_self k⟩] := by
  induction k with
  | zero => rfl
  | succ m ihm =>
    conv => lhs; unfold allFin; rw [ihm, List.map_append, List.map_map, List.map_singleton]
    conv => rhs; arg 1; unfold allFin
    rw [List.map_cons, List.cons_append, List.map_map]
    rfl

private theorem open_chain_sum_eq (k : Nat)
    (M : Fin k → (Bool × Bool) → (Bool × Bool) → F) (b0 : Bool × Bool) :
    ∀ top : Bool × Bool,
      fsum (allFinPairs k) (fun v =>
        if hk : k = 0 then matId4 b0 top
        else (if v ⟨k - 1, by omega⟩ == top then
                fprod (allFin k) (fun i =>
                  M i (if _h : i.val = 0 then b0 else v ⟨i.val - 1, by omega⟩) (v i))
              else fzero)) =
      matProdList ((allFin k).map M) b0 top := by
  induction k with
  | zero =>
    intro top
    simp [allFinPairs, allFin, matProdList, fsum_cons, fsum_nil, fadd_zero]
  | succ k ih =>
    intro top
    -- Expand allFinPairs (k+1) and allFin (k+1)!
    cases k with
    | zero =>
      -- k = 0, so succ k = 1!
      simp [allFinPairs, allBoolPairs, allFin, matProdList, matMul4, matId4,
            fsum_cons, fsum_nil, fprod_cons, fprod_nil, fadd_zero, fmul_one]
      cases top with | mk t0 t1 => cases t0 <;> cases t1 <;>
        simp [fadd_zero, fzero_add, fmul_one, fmul_zero]
    | succ k' =>
      let k := k' + 1
      -- Split off the last matrix M ⟨k, ...⟩!
      have hlast : matProdList ((allFin (k + 1)).map M) b0 top =
          matMul4 (matProdList ((allFin k).map (fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)))
                  (M ⟨k, Nat.lt_succ_self k⟩) b0 top := by
        have hall := allFin_succ_eq_append k
        have hmp_app : ∀ (l1 l2 : List ((Bool × Bool) → (Bool × Bool) → F)),
            matProdList (l1 ++ l2) = matMul4 (matProdList l1) (matProdList l2) := by
          intro l1 l2; induction l1 with
          | nil =>
            simp only [List.nil_append, matProdList, List.foldr_nil]
            funext s t; cases s with | mk s0 s1 => cases s0 <;> cases s1 <;>
              simp [matMul4, allBoolPairs, fsum_cons, fsum_nil, matId4, fone_mul, fzero_mul, fadd_zero, fzero_add]
          | cons A t1 iht1 =>
            have hmassoc : ∀ (X Y Z : (Bool × Bool) → (Bool × Bool) → F),
                matMul4 X (matMul4 Y Z) = matMul4 (matMul4 X Y) Z := by
              intro X Y Z; funext s t; unfold matMul4
              have hl : fsum allBoolPairs (fun u => X s u ⊠ fsum allBoolPairs (fun w => Y u w ⊠ Z w t)) =
                        fsum allBoolPairs (fun u => fsum allBoolPairs (fun w => X s u ⊠ Y u w ⊠ Z w t)) := by
                apply fsum_congr; intro u _; rw [fsum_mul_left]
                exact fsum_congr (fun w _ => (fmul_assoc _ _ _).symm)
              have hr : fsum allBoolPairs (fun w => fsum allBoolPairs (fun u => X s u ⊠ Y u w) ⊠ Z w t) =
                        fsum allBoolPairs (fun w => fsum allBoolPairs (fun u => X s u ⊠ Y u w ⊠ Z w t)) := by
                apply fsum_congr; intro w _; rw [fsum_mul_right]
              rw [hl, hr, fsum_swap]
            change matMul4 A (matProdList (t1 ++ l2)) = matMul4 (matMul4 A (matProdList t1)) (matProdList l2)
            rw [iht1, hmassoc]
        rw [hall, List.map_append, List.map_map, List.map_singleton, hmp_app]
        have hm1 : matProdList [M ⟨k, Nat.lt_succ_self k⟩] = M ⟨k, Nat.lt_succ_self k⟩ := by
          funext s t; simp only [matProdList, List.foldr_cons, List.foldr_nil, matMul4, allBoolPairs, fsum_cons, fsum_nil, matId4]
          cases t with | mk t0 t1 => cases t0 <;> cases t1 <;>
            simp [fmul_one, fmul_zero, fadd_zero, fzero_add]
        rw [hm1]; rfl
      rw [hlast]
      -- Expand LHS over allFinPairs (k+1) = flatMap over allFinPairs k × allBoolPairs!
      have hlhs :
          fsum (allFinPairs (k + 1)) (fun v =>
            if hk : k + 1 = 0 then matId4 b0 top
            else if v ⟨k + 1 - 1, by omega⟩ == top then
              fprod (allFin (k + 1)) (fun i =>
                M i (if h : i.val = 0 then b0 else v ⟨i.val - 1, by omega⟩) (v i))
            else fzero) =
          fsum (allFinPairs k) (fun v' =>
            fprod (allFin k) (fun i =>
              M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                (if h : i.val = 0 then b0 else v' ⟨i.val - 1, by omega⟩) (v' i)) ⊠
            M ⟨k, Nat.lt_succ_self k⟩ (v' ⟨k - 1, by omega⟩) top) := by
        have hflat : ∀ l : List (Fin k → Bool × Bool),
            fsum (l.flatMap (fun f => allBoolPairs.map (fun p (i : Fin (k + 1)) =>
              if h : i.val < k then f ⟨i.val, h⟩ else p)))
              (fun v => if v ⟨k, Nat.lt_succ_self k⟩ == top then
                fprod (allFin (k + 1)) (fun i =>
                  M i (if _h : i.val = 0 then b0 else v ⟨i.val - 1, by omega⟩) (v i))
                else fzero) =
            fsum l (fun v' =>
              fprod (allFin k) (fun i =>
                M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                  (if h : i.val = 0 then b0 else v' ⟨i.val - 1, by omega⟩) (v' i)) ⊠
              M ⟨k, Nat.lt_succ_self k⟩ (v' ⟨k - 1, by omega⟩) top) := by
          intro l; induction l with
          | nil => rfl
          | cons f fs ihfs =>
            rw [List.flatMap_cons, fsum_append, fsum_cons, ihfs]
            congr 1
            rw [fsum_map]
            -- Only p = top survives in allBoolPairs!
            have htop_only : ∀ p : Bool × Bool,
                (if (if h : k < k then f ⟨k, h⟩ else p) == top then
                  fprod (allFin (k + 1)) (fun i =>
                    M i (if h : i.val = 0 then b0 else (if h2 : i.val - 1 < k then f ⟨i.val - 1, h2⟩ else p))
                        (if h : i.val < k then f ⟨i.val, h⟩ else p))
                 else fzero) =
                (if p == top then
                  fprod (allFin k) (fun i =>
                    M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                      (if h : i.val = 0 then b0 else f ⟨i.val - 1, by omega⟩) (f i)) ⊠
                  M ⟨k, Nat.lt_succ_self k⟩ (f ⟨k - 1, by omega⟩) top
                 else fzero) := by
              intro p
              simp only [Nat.lt_irrefl, dite_false]
              cases hpt : (p == top) with
              | false => rfl
              | true =>
                have hp_eq : p = top := by
                  cases p; cases top; simp_all
                subst hp_eq
                -- Split fprod (allFin (k+1)) into fprod (allFin k) * last!
                have hall := allFin_succ_eq_append k
                have hfp_app : ∀ (α : Type) (l1 l2 : List α) (g : α → F),
                    fprod (l1 ++ l2) g = fprod l1 g ⊠ fprod l2 g := by
                  intro α l1 l2 g; induction l1 with
                  | nil => simp [fprod_nil, fone_mul]
                  | cons a t iha => simp [fprod_cons, iha, fmul_assoc]
                have hfp_map : ∀ (α β : Type) (l : List α) (fn : α → β) (g : β → F),
                    fprod (l.map fn) g = fprod l (fun x => g (fn x)) := by
                  intro α β l fn g; induction l with
                  | nil => rfl
                  | cons a t iha => simp [fprod_cons, iha]
                rw [hall, hfp_app, hfp_map, fprod_cons, fprod_nil, fmul_one]
                have hk0 : ¬ (k = 0) := by omega
                have hkm1 : k - 1 < k := by omega
                simp only [hk0, dite_false, hkm1, dite_true, Nat.lt_irrefl]
                apply congrArg (fun x => x ⊠ M ⟨k, Nat.lt_succ_self k⟩ (f ⟨k - 1, by omega⟩) p)
                apply fprod_congr; intro i _
                have hi : i.val < k := i.isLt
                simp only [hi, dite_true]
                cases i with | mk iv ilt =>
                by_cases h0 : iv = 0
                · subst h0; simp only [dite_true]
                · have him1 : iv - 1 < k := by omega
                  simp only [h0, him1, dite_false, dite_true]
            rw [fsum_congr (fun p _ => htop_only p)]
            cases top with | mk t0 t1 => cases t0 <;> cases t1 <;>
              simp [allBoolPairs, fsum_cons, fsum_nil, fadd_zero, fzero_add]
        simp only [Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, dite_false]
        exact hflat (allFinPairs k)
      rw [hlhs]
      -- Now split the sum over allFinPairs k by the value of v' ⟨k - 1, _⟩ ∈ allBoolPairs and apply ih!
      have hsplit : ∀ (g : (Fin k → Bool × Bool) → F),
          fsum (allFinPairs k) g =
          fsum allBoolPairs (fun u =>
            fsum (allFinPairs k) (fun v' => if v' ⟨k - 1, by omega⟩ == u then g v' else fzero)) := by
        intro g
        rw [fsum_swap]
        apply fsum_congr; intro v' _
        cases v' ⟨k - 1, by omega⟩ with | mk u0 u1 => cases u0 <;> cases u1 <;>
          simp [allBoolPairs, fsum_cons, fsum_nil, fadd_zero, fzero_add]
      rw [hsplit]
      unfold matMul4
      have hterm : ∀ u : Bool × Bool,
          fsum (allFinPairs k) (fun v' =>
            if v' ⟨k - 1, by omega⟩ == u then
              fprod (allFin k) (fun i =>
                M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
                  (if h : i.val = 0 then b0 else v' ⟨i.val - 1, by omega⟩) (v' i)) ⊠
              M ⟨k, Nat.lt_succ_self k⟩ (v' ⟨k - 1, by omega⟩) top
            else fzero) =
          matProdList ((allFin k).map (fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩)) b0 u ⊠
          M ⟨k, Nat.lt_succ_self k⟩ u top := by
        intro u
        rw [← ih (fun i => M ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) u, fsum_mul_right]
        apply fsum_congr; intro v' _
        have hk0 : ¬ (k' + 1 = 0) := Nat.succ_ne_zero k'
        simp only [hk0, dite_false]
        cases huv : (v' ⟨k - 1, by omega⟩ == u) with
        | false => simp [fzero_mul]
        | true =>
          have hv_eq : v' ⟨k - 1, by omega⟩ = u := beq_iff_eq.mp huv
          rw [hv_eq]; simp only [ite_true]; rfl
      exact fsum_congr (fun u _ => hterm u)

/-- **Unified `2 × n` Exact Transfer Matrix Theorem**:
    For EVERY `n ≥ 1`, EVERY `(a, b, c, d)` and EVERY `specs : Fin n → RowSpec`:
    `ZRowSpecs n a b c d specs` equals the exact 4-eigenvalue sum! -/
theorem ZRowSpecs_eq_eigenvalues (n : Nat) (hn : 0 < n) (a b c d : F) (specs : Fin n → RowSpec) :
    ZRowSpecs n a b c d specs =
    (fprod (allFin n) (fun y => (rowEvenSym2 a b c d (specs y)).diag ⊞ (rowEvenSym2 a b c d (specs y)).off) ⊞
     fprod (allFin n) (fun y => (rowEvenSym2 a b c d (specs y)).diag ⊟ (rowEvenSym2 a b c d (specs y)).off)) ⊞
    (fprod (allFin n) (fun y => (rowOddSym2 a b c d (specs y)).diag ⊞ (rowOddSym2 a b c d (specs y)).off) ⊞
     fprod (allFin n) (fun y => (rowOddSym2 a b c d (specs y)).diag ⊟ (rowOddSym2 a b c d (specs y)).off)) := by
  -- Step 1: Split allEdgeCfgs 2 n into horizontal edges (false, _, _) and vertical edges (true, _, _)
  let hEdges : List (Edge 2 n) := (allVertices 2 n).map (fun v => (false, v))
  let vEdges : List (Edge 2 n) := (allVertices 2 n).map (fun v => (true, v))
  have hall_eq : allEdges 2 n = hEdges ++ vEdges := by
    simp [allEdges, listProd, hEdges, vEdges]
  have hdisj : ∀ e ∈ hEdges, e ∉ vEdges := by
    intro e he hv
    rcases List.mem_map.mp he with ⟨_, _, rfl⟩
    rcases List.mem_map.mp hv with ⟨_, _, h2⟩
    cases h2
  -- Rewrite ZRowSpecs by splitting horizontal and vertical edges!
  unfold ZRowSpecs allEdgeCfgs
  rw [hall_eq, fsum_allBoolFuns_append hEdges vEdges hdisj]
  -- Step 2: For each fixed vertical assignment fv, factor the horizontal sum over y ∈ Fin n!
  let M : Fin n → (Bool × Bool) → (Bool × Bool) → F :=
    fun y => rowEntry a b c d (specs y)
  have hinner : ∀ fv : Edge 2 n → Bool,
      fsum (allBoolFuns hEdges) (fun fh =>
        let σ := fun e => if e ∈ hEdges then fh e else fv e
        if isValid8vx σ && (allFin n).all (fun y =>
          rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y)))
        then rawWeight a b c d σ else fzero) =
      fprod (allFin n) (fun y =>
        M y (fv (true, ⟨0, by decide⟩, finPred y), fv (true, ⟨1, by decide⟩, finPred y))
            (fv (true, ⟨0, by decide⟩, y), fv (true, ⟨1, by decide⟩, y))) := by
    intro fv
    -- Map fh ∈ allBoolFuns hEdges bijectively to h : Fin n → Bool × Bool via allFinPairs n!
    let toH (fh : Edge 2 n → Bool) : Fin n → Bool × Bool :=
      fun y => (fh (false, ⟨0, by decide⟩, y), fh (false, ⟨1, by decide⟩, y))
    let fromH (h : Fin n → Bool × Bool) : Edge 2 n → Bool :=
      fun e => match e with
        | (false, ⟨0, _⟩, y) => (h y).1
        | (false, ⟨1, _⟩, y) => (h y).2
        | (true, _, _) => false
    have hnd_h : (allBoolFuns hEdges).Nodup :=
      nodup_allBoolFuns hEdges (nodup_map_on (nodup_allVertices 2 n) (fun _ _ _ _ h => (Prod.mk.inj h).2))
    have hbij_h : fsum (allBoolFuns hEdges) (fun fh =>
        let σ := fun e => if e ∈ hEdges then fh e else fv e
        if isValid8vx σ && (allFin n).all (fun y =>
          rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y)))
        then rawWeight a b c d σ else fzero) =
        fsum (allFinPairs n) (fun h =>
          fprod (allFin n) (fun y =>
            let bot := (fv (true, ⟨0, by decide⟩, finPred y), fv (true, ⟨1, by decide⟩, finPred y))
            let top := (fv (true, ⟨0, by decide⟩, y), fv (true, ⟨1, by decide⟩, y))
            let h0 := (h y).1; let h1 := (h y).2
            let v0 := !(xor (xor h0 top.1) (xor h1 bot.1))
            let v1 := !(xor (xor h1 top.2) (xor h0 bot.2))
            let p0 := pairOf (localType8 h0 top.1 h1 bot.1)
            let p1 := pairOf (localType8 h1 top.2 h0 bot.2)
            if v0 && v1 && rowSpecAllows (specs y) p0 p1 then
              pairWeight a b c d p0 ⊠ pairWeight a b c d p1
            else fzero)) := by
      -- Prove Perm between (allBoolFuns hEdges).map toH and allFinPairs n!
      have hperm : ((allBoolFuns hEdges).map toH).Perm (allFinPairs n) := by
        have hnd1 : ((allBoolFuns hEdges).map toH).Nodup :=
          nodup_map_on hnd_h (fun f1 hf1 f2 hf2 heq => by
            funext e
            rcases e with ⟨b, x, y⟩
            cases b with
            | true =>
              rw [allBoolFuns_eq_false_outside hEdges f1 hf1 _ (by
                    intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h),
                  allBoolFuns_eq_false_outside hEdges f2 hf2 _ (by
                    intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h)]
            | false =>
              have hy := congrFun heq y
              unfold toH at hy
              cases x with | mk xv hlt =>
              match xv, hlt with
              | 0, _ => exact (Prod.mk.inj hy).1
              | 1, _ => exact (Prod.mk.inj hy).2)
        refine (List.perm_ext_iff_of_nodup hnd1 (nodup_allFinPairs n)).mpr (fun h => ?_)
        constructor
        · intro _; exact mem_allFinPairs n h
        · intro _
          refine List.mem_map.mpr ⟨fromH h, mem_allBoolFuns hEdges (fromH h) (fun e he => by
            rcases e with ⟨b, x, y⟩
            cases b with
            | true => rfl
            | false => exact absurd (List.mem_map.mpr ⟨(x, y), mem_allVertices 2 n (x, y), rfl⟩) he), ?_⟩
          funext y; rfl
      rw [← fsum_perm hperm, fsum_map]
      apply fsum_congr; intro fh _
      -- Show the integrand for σ = combine fh fv equals the row-wise product over y ∈ allFin n!
      let σ : EdgeCfg 2 n := fun e => if e ∈ hEdges then fh e else fv e
      have hσ_h : ∀ (x : Fin 2) (y : Fin n), σ (false, x, y) = fh (false, x, y) := by
        intro x y; unfold σ
        have hm : (false, x, y) ∈ hEdges := List.mem_map.mpr ⟨(x, y), mem_allVertices 2 n (x, y), rfl⟩
        simp [hm]
      have hσ_v : ∀ (x : Fin 2) (y : Fin n), σ (true, x, y) = fv (true, x, y) := by
        intro x y; unfold σ
        have hnm : (true, x, y) ∉ hEdges := by
          intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h
        simp [hnm]
      -- Note: allVertices 2 n = (allFin n).map (0, ·) ++ (allFin n).map (1, ·)
      have hv_split : ∀ g : Vertex 2 n → F,
          fprod (allVertices 2 n) g =
          fprod (allFin n) (fun y => g (⟨0, by decide⟩, y) ⊠ g (⟨1, by decide⟩, y)) := by
        intro g
        have h1 : allVertices 2 n = (allFin n).map (fun y => (⟨0, by decide⟩, y)) ++
                                    (allFin n).map (fun y => (⟨1, by decide⟩, y)) := by
          simp [allVertices, listProd, allFin]
        have hfp_app : ∀ (l1 l2 : List (Vertex 2 n)), fprod (l1 ++ l2) g = fprod l1 g ⊠ fprod l2 g := by
          intro l1 l2; induction l1 with
          | nil => simp [fprod_nil, fone_mul]
          | cons a t iha => simp [fprod_cons, iha, fmul_assoc]
        have hfp_map : ∀ (l : List (Fin n)) (fn : Fin n → Vertex 2 n),
            fprod (l.map fn) g = fprod l (fun y => g (fn y)) := by
          intro l fn; induction l with
          | nil => rfl
          | cons a t iha => simp [fprod_cons, iha]
        rw [h1, hfp_app, hfp_map, hfp_map, ← fprod_mul]
      have hall_split : ∀ p : Vertex 2 n → Bool,
          (allVertices 2 n).all p = (allFin n).all (fun y => p (⟨0, by decide⟩, y) && p (⟨1, by decide⟩, y)) := by
        intro p
        have h1 : allVertices 2 n = (allFin n).map (fun y => (⟨0, by decide⟩, y)) ++
                                    (allFin n).map (fun y => (⟨1, by decide⟩, y)) := by
          simp [allVertices, listProd, allFin]
        rw [h1, List.all_append]
        have hm : ∀ (l : List (Fin n)) (q1 q2 : Fin n → Bool),
            (l.all q1 && l.all q2) = l.all (fun y => q1 y && q2 y) := by
          intro l q1 q2; induction l with
          | nil => rfl
          | cons a t ihl =>
            simp only [List.all_cons, ← ihl]
            cases q1 a <;> cases q2 a <;> cases t.all q1 <;> cases t.all q2 <;> rfl
        have hm2 : ∀ (l : List (Fin n)) (fn : Fin n → Vertex 2 n),
            (l.map fn).all p = l.all (fun y => p (fn y)) := by
          intro l fn; induction l with
          | nil => rfl
          | cons a t ihl => simp [ihl]
        rw [hm2, hm2, hm]
      have hfp_ite : ∀ (l : List (Fin n)) (cond : Fin n → Bool) (val : Fin n → F),
          (if l.all cond then fprod l val else fzero) = fprod l (fun y => if cond y then val y else fzero) := by
        intro l cond val; induction l with
        | nil => rfl
        | cons y t ihl =>
          simp only [List.all_cons, fprod_cons]
          by_cases hcy : cond y = true
          · simp only [hcy, Bool.true_and, ite_true, ← ihl]
            by_cases ht : t.all cond = true
            · simp only [ht, ite_true]
            · have htf : t.all cond = false := by cases h : t.all cond <;> simp_all
              simp only [htf, Bool.false_eq_true, ite_false, fmul_zero]
          · have hcf : cond y = false := by cases h : cond y <;> simp_all
            simp only [hcf, Bool.false_and, Bool.false_eq_true, ite_false, fzero_mul]
      have hcond_eq :
          (isValid8vx σ && (allFin n).all (fun y =>
            rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y)))) =
          (allFin n).all (fun y =>
            vertexValid σ (⟨0, by decide⟩, y) && vertexValid σ (⟨1, by decide⟩, y) &&
            rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y))) := by
        unfold isValid8vx
        rw [hall_split]
        have hm : ∀ (l : List (Fin n)) (q1 q2 : Fin n → Bool),
            (l.all q1 && l.all q2) = l.all (fun y => q1 y && q2 y) := by
          intro l q1 q2; induction l with
          | nil => rfl
          | cons a t ihl =>
            simp only [List.all_cons, ← ihl]
            cases q1 a <;> cases q2 a <;> cases t.all q1 <;> cases t.all q2 <;> rfl
        exact hm (allFin n) _ _
      dsimp only
      change (if isValid8vx σ && (allFin n).all (fun y =>
            rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y)))
          then rawWeight a b c d σ else fzero) = _
      rw [hcond_eq]
      unfold rawWeight
      rw [hv_split, hfp_ite]
      apply fprod_congr; intro y _
      -- Match finPred ⟨0, _⟩ = ⟨1, _⟩ and finPred ⟨1, _⟩ = ⟨0, _⟩ on Fin 2!
      have hp0 : finPred (⟨0, by decide⟩ : Fin 2) = ⟨1, by decide⟩ := rfl
      have hp1 : finPred (⟨1, by decide⟩ : Fin 2) = ⟨0, by decide⟩ := rfl
      unfold vertexValid vpair vtype8 edgeEast edgeNorth edgeWest edgeSouth toH
      dsimp only
      rw [hp0, hp1, hσ_h, hσ_h, hσ_v, hσ_v, hσ_v, hσ_v]
    rw [hbij_h]
    -- Now factor fsum (allFinPairs n) (fun h => fprod (allFin n) (fun y => rowFun y (h y)))!
    have hfactor : ∀ (k : Nat) (rf : Fin k → (Bool × Bool) → F),
        fsum (allFinPairs k) (fun h => fprod (allFin k) (fun y => rf y (h y))) =
        fprod (allFin k) (fun y =>
          (rf y (false, false) ⊞ rf y (false, true)) ⊞ (rf y (true, false) ⊞ rf y (true, true))) := by
      intro k rf; induction k with
      | zero => simp [allFinPairs, allFin, fsum_cons, fsum_nil, fprod_nil, fadd_zero]
      | succ k ihk =>
        have hall := allFin_succ_eq_append k
        have hfp_app : ∀ (α : Type) (l1 l2 : List α) (g : α → F), fprod (l1 ++ l2) g = fprod l1 g ⊠ fprod l2 g := by
          intro α l1 l2 g; induction l1 with
          | nil => simp [fprod_nil, fone_mul]
          | cons a t iha => simp [fprod_cons, iha, fmul_assoc]
        have hfp_map : ∀ (α β : Type) (l : List α) (fn : α → β) (g : β → F), fprod (l.map fn) g = fprod l (fun x => g (fn x)) := by
          intro α β l fn g; induction l with
          | nil => rfl
          | cons a t iha => simp [fprod_cons, iha]
        rw [hall, hfp_app, hfp_map, fprod_cons, fprod_nil, fmul_one]
        rw [← ihk (fun y => rf ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩)]
        rw [fsum_mul_right]
        have hfl : ∀ l : List (Fin k → Bool × Bool),
            fsum (l.flatMap (fun f => allBoolPairs.map (fun p (i : Fin (k + 1)) =>
              if h : i.val < k then f ⟨i.val, h⟩ else p)))
              (fun h => fprod ((allFin k).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨k, Nat.lt_succ_self k⟩])
                (fun y => rf y (h y))) =
            fsum l (fun f =>
              fprod (allFin k) (fun y => rf ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ (f y)) ⊠
              ((rf ⟨k, Nat.lt_succ_self k⟩ (false, false) ⊞ rf ⟨k, Nat.lt_succ_self k⟩ (false, true)) ⊞
               (rf ⟨k, Nat.lt_succ_self k⟩ (true, false) ⊞ rf ⟨k, Nat.lt_succ_self k⟩ (true, true)))) := by
          intro l; induction l with
          | nil => rfl
          | cons f fs ihfs =>
            rw [List.flatMap_cons, fsum_append, fsum_cons, ihfs]
            congr 1
            rw [fsum_map]
            have hstep : ∀ p : Bool × Bool,
                fprod ((allFin k).map (fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩) ++ [⟨k, Nat.lt_succ_self k⟩])
                  (fun y => rf y (if h : y.val < k then f ⟨y.val, h⟩ else p)) =
                fprod (allFin k) (fun y => rf ⟨y.val, Nat.lt_succ_of_lt y.isLt⟩ (f y)) ⊠
                rf ⟨k, Nat.lt_succ_self k⟩ p := by
              intro p
              rw [hfp_app, hfp_map, fprod_cons, fprod_nil, fmul_one]
              simp only [Nat.lt_irrefl, dite_false]
              congr 1
              apply fprod_congr; intro y _
              simp [y.isLt]
            rw [fsum_congr (fun p _ => hstep p)]
            simp only [allBoolPairs, fsum_cons, fsum_nil, fadd_zero, fleft_distrib]
            rw [← fadd_assoc]
        exact hfl (allFinPairs k)
    exact hfactor n (fun y hp =>
      let bot := (fv (true, ⟨0, by decide⟩, finPred y), fv (true, ⟨1, by decide⟩, finPred y))
      let top := (fv (true, ⟨0, by decide⟩, y), fv (true, ⟨1, by decide⟩, y))
      let v0 := !(xor (xor hp.1 top.1) (xor hp.2 bot.1))
      let v1 := !(xor (xor hp.2 top.2) (xor hp.1 bot.2))
      let p0 := pairOf (localType8 hp.1 top.1 hp.2 bot.1)
      let p1 := pairOf (localType8 hp.2 top.2 hp.1 bot.2)
      if v0 && v1 && rowSpecAllows (specs y) p0 p1 then
        pairWeight a b c d p0 ⊠ pairWeight a b c d p1
      else fzero)
  rw [fsum_congr (fun fv _ => hinner fv)]
  -- Step 3: Map fv ∈ allBoolFuns vEdges bijectively to v : Fin n → Bool × Bool via allFinPairs n!
  let toV (fv : Edge 2 n → Bool) : Fin n → Bool × Bool :=
    fun y => (fv (true, ⟨0, by decide⟩, y), fv (true, ⟨1, by decide⟩, y))
  let fromV (v : Fin n → Bool × Bool) : Edge 2 n → Bool :=
    fun e => match e with
      | (true, ⟨0, _⟩, y) => (v y).1
      | (true, ⟨1, _⟩, y) => (v y).2
      | (false, _, _) => false
  have hnd_v : (allBoolFuns vEdges).Nodup :=
    nodup_allBoolFuns vEdges (nodup_map_on (nodup_allVertices 2 n) (fun _ _ _ _ h => (Prod.mk.inj h).2))
  have hperm_v : ((allBoolFuns vEdges).map toV).Perm (allFinPairs n) := by
    have hnd1 : ((allBoolFuns vEdges).map toV).Nodup :=
      nodup_map_on hnd_v (fun f1 hf1 f2 hf2 heq => by
        funext e; rcases e with ⟨b, x, y⟩
        cases b with
        | false =>
          rw [allBoolFuns_eq_false_outside vEdges f1 hf1 _ (by intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h),
              allBoolFuns_eq_false_outside vEdges f2 hf2 _ (by intro hm; rcases List.mem_map.mp hm with ⟨_, _, h⟩; cases h)]
        | true =>
          have hy := congrFun heq y; unfold toV at hy
          cases x with | mk xv hlt =>
          match xv, hlt with
          | 0, _ => exact (Prod.mk.inj hy).1
          | 1, _ => exact (Prod.mk.inj hy).2)
    refine (List.perm_ext_iff_of_nodup hnd1 (nodup_allFinPairs n)).mpr (fun v => ?_)
    constructor
    · intro _; exact mem_allFinPairs n v
    · intro _
      refine List.mem_map.mpr ⟨fromV v, mem_allBoolFuns vEdges (fromV v) (fun e he => by
        rcases e with ⟨b, x, y⟩
        cases b with
        | false => rfl
        | true => exact absurd (List.mem_map.mpr ⟨(x, y), mem_allVertices 2 n (x, y), rfl⟩) he), ?_⟩
      funext y; rfl
  have hv_sum :
      fsum (allBoolFuns vEdges) (fun fv =>
        fprod (allFin n) (fun y => M y (toV fv (finPred y)) (toV fv y))) =
      fsum (allFinPairs n) (fun v =>
        fprod (allFin n) (fun y => M y (v (finPred y)) (v y))) := by
    rw [← fsum_perm hperm_v, fsum_map]
  rw [hv_sum]
  -- Step 4: Split v by s = v ⟨n - 1, _⟩ ∈ allBoolPairs and apply open_chain_sum_eq!
  have htrace :
      fsum (allFinPairs n) (fun v => fprod (allFin n) (fun y => M y (v (finPred y)) (v y))) =
      matTrace4 (matProdList ((allFin n).map M)) := by
    have hsplit :
        fsum (allFinPairs n) (fun v => fprod (allFin n) (fun y => M y (v (finPred y)) (v y))) =
        fsum allBoolPairs (fun s =>
          fsum (allFinPairs n) (fun v =>
            if v ⟨n - 1, by omega⟩ == s then
              fprod (allFin n) (fun y =>
                M y (if h : y.val = 0 then s else v ⟨y.val - 1, by omega⟩) (v y))
            else fzero)) := by
      rw [fsum_swap]
      apply fsum_congr; intro v _
      have hterm : ∀ s : Bool × Bool,
          (if v ⟨n - 1, by omega⟩ == s then
            fprod (allFin n) (fun y => M y (if h : y.val = 0 then s else v ⟨y.val - 1, by omega⟩) (v y))
           else fzero) =
          (if v ⟨n - 1, by omega⟩ == s then
            fprod (allFin n) (fun y => M y (v (finPred y)) (v y))
           else fzero) := by
        intro s
        cases hvs : (v ⟨n - 1, by omega⟩ == s) with
        | false => rfl
        | true =>
          have hveq : v ⟨n - 1, by omega⟩ = s := beq_iff_eq.mp hvs
          congr 1; apply fprod_congr; intro y _
          unfold finPred
          by_cases h0 : y.val = 0
          · simp [h0, hveq]
          · simp [h0]
      rw [fsum_congr (fun s _ => hterm s)]
      cases v ⟨n - 1, by omega⟩ with | mk u0 u1 => cases u0 <;> cases u1 <;>
        simp [allBoolPairs, fsum_cons, fsum_nil, fadd_zero, fzero_add]
    rw [hsplit]
    have hne : ¬ (n = 0) := by omega
    have heach : ∀ s : Bool × Bool,
        fsum (allFinPairs n) (fun v =>
          if v ⟨n - 1, by omega⟩ == s then
            fprod (allFin n) (fun y => M y (if h : y.val = 0 then s else v ⟨y.val - 1, by omega⟩) (v y))
          else fzero) =
        matProdList ((allFin n).map M) s s := by
      intro s
      have hoc := open_chain_sum_eq n M s s
      simp only [hne, dite_false] at hoc
      exact hoc
    rw [fsum_congr (fun s _ => heach s)]
    unfold matTrace4
    simp only [allBoolPairs, fsum_cons, fsum_nil, fadd_zero]
    rw [fadd_assoc]
  rw [htrace]
  -- Step 5: Rewrite each M y = blockMat4 (rowEvenSym2 ...) (rowOddSym2 ...), apply matProdList_blockMat4 & sym2Prod_trace!
  have hM_eq : (allFin n).map M =
      ((allFin n).map (fun y => (rowEvenSym2 a b c d (specs y), rowOddSym2 a b c d (specs y)))).map
        (fun p => blockMat4 p.1 p.2) := by
    rw [List.map_map]
    apply List.map_congr_left; intro y _
    funext bot top
    exact rowEntry_block_structure a b c d (specs y) bot top
  rw [hM_eq, matProdList_blockMat4, matTrace4_blockMat4, sym2Prod_trace, sym2Prod_trace]
  simp only [List.map_map]
  have hfp_map : ∀ (β : Type) (l : List (Fin n)) (fn : Fin n → β) (g : β → F),
      fprod (l.map fn) g = fprod l (fun y => g (fn y)) := by
    intro β l fn g; induction l with
    | nil => rfl
    | cons a t iha => simp [fprod_cons, iha]
  rw [hfp_map, hfp_map, hfp_map, hfp_map]; rfl

end TransferMatrix2xn


/-! ## Section 5: Explicit Finite-Volume Counterexample Families (`2×2`, `2×4`, `2×2k`) -/

section Counterexamples
variable {F : Type} [AOF F]

/-- Absolute value in `AOF F`. -/
noncomputable def fabs (x : F) : F :=
  @ite _ (fzero ≼ x) (Classical.propDecidable _) x (fneg x)

theorem fabs_of_nonneg {x : F} (h : fzero ≼ x) : fabs x = x := by
  unfold fabs; cases Classical.propDecidable (fzero ≼ x) with
  | isTrue _ => rfl
  | isFalse nh => exact absurd h nh

theorem fabs_of_not_nonneg {x : F} (h : ¬ fzero ≼ x) : fabs x = fneg x := by
  unfold fabs; cases Classical.propDecidable (fzero ≼ x) with
  | isTrue yh => exact absurd yh h
  | isFalse _ => rfl

theorem fabs_nonneg (x : F) : fzero ≼ fabs x := by
  by_cases h : fzero ≼ x
  · rw [fabs_of_nonneg h]; exact h
  · rw [fabs_of_not_nonneg h]; apply fneg_nonneg.mpr
    cases fle_total fzero x with
    | inl hle => exact absurd hle h
    | inr hge => exact hge

theorem fabs_le_iff {x b : F} : fabs x ≼ b ↔ (fneg b ≼ x ∧ x ≼ b) := by
  by_cases h : fzero ≼ x
  · rw [fabs_of_nonneg h]
    constructor
    · intro hxb
      have hnb : fneg b ≼ fzero := by
        have := fneg_le_neg (fle_trans h hxb); rw [fneg_zero] at this; exact this
      exact ⟨fle_trans hnb h, hxb⟩
    · exact And.right
  · rw [fabs_of_not_nonneg h]
    constructor
    · intro hnxb
      have h1 := fneg_le_neg hnxb; rw [fneg_neg] at h1
      have hx0 : x ≼ fzero := by
        cases fle_total fzero x with
        | inl hle => exact absurd hle h
        | inr hge => exact hge
      exact ⟨h1, fle_trans hx0 (fle_trans (fneg_nonneg.mpr hx0) hnxb)⟩
    · intro ⟨hnbx, _⟩
      have h1 := fneg_le_neg hnbx; rw [fneg_neg] at h1; exact h1

theorem fabs_lt_iff {x b : F} : fabs x ≺ b ↔ (fneg b ≺ x ∧ x ≺ b) := by
  by_cases h : fzero ≼ x
  · rw [fabs_of_nonneg h]
    constructor
    · intro hxb
      have hbpos : fzero ≺ b := flt_of_le_of_lt h hxb
      have hnb : fneg b ≺ fzero := by
        rw [← fsub_pos]; unfold fsub; rw [fzero_add, fneg_neg]; exact hbpos
      exact ⟨flt_of_lt_of_le hnb h, hxb⟩
    · exact And.right
  · rw [fabs_of_not_nonneg h]
    constructor
    · intro hnxb
      have hx0 : x ≼ fzero := by
        cases fle_total fzero x with
        | inl hle => exact absurd hle h
        | inr hge => exact hge
      have hbpos : fzero ≺ b := flt_of_le_of_lt (fneg_nonneg.mpr hx0) hnxb
      have h1 : fneg b ≺ x := by
        rw [← fsub_pos]; unfold fsub; rw [fneg_neg, fadd_comm]
        have h2 := fsub_pos.mpr hnxb; unfold fsub at h2; rw [fneg_neg] at h2; exact h2
      exact ⟨h1, flt_of_le_of_lt hx0 hbpos⟩
    · intro ⟨hnbx, _⟩
      rw [← fsub_pos]; unfold fsub; rw [fneg_neg, fadd_comm]
      have h1 := fsub_pos.mpr hnbx
      unfold fsub at h1; rw [fneg_neg] at h1; exact h1

theorem fpow_abs_bound {x M : F} (hM : fabs x ≼ M) :
    ∀ n : Nat, fneg (fpow M n) ≼ fpow x n ∧ fpow x n ≼ fpow M n := by
  intro n
  have hM0 : fzero ≼ M := fle_trans (fabs_nonneg x) hM
  have ⟨hlo, hhi⟩ := fabs_le_iff.mp hM
  induction n with
  | zero =>
    simp only [fpow]
    have h01 : (fzero : F) ≼ fone := fzero_le_one
    exact ⟨fle_trans (by have := fneg_le_neg h01; rw [fneg_zero] at this; exact this) h01,
           fle_refl fone⟩
  | succ n ih =>
    simp only [fpow]
    have hMn : fzero ≼ fpow M n := fpow_nonneg hM0 n
    cases fle_total fzero x with
    | inl hx0 =>
      constructor
      · have h1 := fmul_le_mul_of_nonneg_right ih.1 hx0
        have h2 := fmul_le_mul_of_nonneg_left hhi hMn
        have h3 := fneg_le_neg h2
        rw [fneg_mul] at h1
        exact fle_trans h3 h1
      · exact fle_trans (fmul_le_mul_of_nonneg_right ih.2 hx0) (fmul_le_mul_of_nonneg_left hhi hMn)
    | inr hx0 =>
      have hnx0 : fzero ≼ fneg x := fneg_nonneg.mpr hx0
      have hnxM : fneg x ≼ M := by have := fneg_le_neg hlo; rw [fneg_neg] at this; exact this
      constructor
      · have h1 := fmul_le_mul_of_nonneg_right ih.2 hnx0
        have h2 := fmul_le_mul_of_nonneg_left hnxM hMn
        have h3 := fneg_le_neg (fle_trans h1 h2)
        rw [fmul_neg, fneg_neg] at h3
        exact h3
      · have ha := fmul_le_mul_of_nonneg_right ih.1 hnx0
        have hb := fneg_le_neg ha
        rw [fneg_mul, fmul_neg, fneg_neg, fmul_neg, fneg_neg] at hb
        have hc := fmul_le_mul_of_nonneg_left hnxM hMn
        rw [fmul_neg] at hc
        exact fle_trans hb hc

theorem fpow_ratio_ge {M L ε : F} (hM0 : fzero ≼ M) (hML : M ≺ L) (hε : fzero ≺ ε) :
    ∃ K : Nat, ∀ m : Nat, K ≤ m → fpow M m ≺ ε ⊠ fpow L m := by
  have hLpos : fzero ≺ L := flt_of_le_of_lt hM0 hML
  have hLnz : L ≠ fzero := Ne.symm (fne_of_lt hLpos)
  have hLinv : fzero ≺ finv L := finv_pos hLpos
  let r : F := M ⊘ L
  have hr0 : fzero ≼ r := fmul_nonneg hM0 (fle_of_lt hLinv)
  have hr1 : r ≺ fone := by
    have h1 := fmul_lt_mul_of_pos_right hML hLinv
    rw [fmul_inv_cancel hLnz] at h1; exact h1
  obtain ⟨K, hK⟩ := exists_fpow_lt hr0 hr1 hε
  refine ⟨K, fun m hm => ?_⟩
  have hrpow : fpow r m ≼ fpow r K := by
    have hdiff : m = K + (m - K) := by omega
    rw [hdiff, fpow_add]
    have hle1 : fpow r (m - K) ≼ fone := by
      have h1 := fpow_le_pow hr0 (fle_of_lt hr1) (m - K)
      have hp1 : ∀ j, fpow (fone : F) j = fone := by
        intro j; induction j with | zero => rfl | succ j ih => rw [fpow, ih, fone_mul]
      rw [hp1] at h1; exact h1
    have hmul := fmul_le_mul_of_nonneg_left hle1 (fpow_nonneg hr0 K)
    rw [fmul_one] at hmul; exact hmul
  have hlt : fpow r m ≺ ε := flt_of_le_of_lt hrpow hK
  have hmul := fmul_lt_mul_of_pos_right hlt (fpow_pos hLpos m)
  have hlhs : fpow r m ⊠ fpow L m = fpow M m := by
    rw [← fpow_mul_distrib]
    have hrL : r ⊠ L = M := by
      unfold r fdiv; rw [fmul_assoc, fmul_comm (finv L) L, fmul_inv_cancel hLnz, fmul_one]
    rw [hrL]
  rw [hlhs] at hmul; exact hmul

/-! ### Bridge from `ZPart` / `ZPairSet` on `T_{2, n}` to `ZRowSpecs` -/

theorem ZPart_2_eq_ZRowSpecs (n : Nat) (a b c d : F) :
    ZPart 2 n a b c d = ZRowSpecs n a b c d (fun _ => .free) := by
  unfold ZPart ZRowSpecs cfgWeight
  apply fsum_congr; intro σ _
  have hall : (allFin n).all (fun y =>
      rowSpecAllows .free (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y))) = true := by
    rw [List.all_eq_true]; intro y _; rfl
  rw [hall, Bool.and_true]

theorem ZPairSet_2_eq_ZRowSpecs (n : Nat) (a b c d : F) (P : VertexPair → Bool)
    (C : Vertex 2 n → Bool) (specs : Fin n → RowSpec)
    (hmatch : ∀ y : Fin n,
      (C (⟨0, by decide⟩, y) = false ∧ C (⟨1, by decide⟩, y) = false ∧ specs y = .free) ∨
      (C (⟨0, by decide⟩, y) = true  ∧ C (⟨1, by decide⟩, y) = false ∧ specs y = .leftIs P) ∨
      (C (⟨0, by decide⟩, y) = false ∧ C (⟨1, by decide⟩, y) = true  ∧ specs y = .rightIs P) ∨
      (C (⟨0, by decide⟩, y) = true  ∧ C (⟨1, by decide⟩, y) = true  ∧ specs y = .bothIn P)) :
    ZPairSet 2 n a b c d P C = ZRowSpecs n a b c d specs := by
  unfold ZPairSet ZRowSpecs cfgWeight
  apply fsum_congr; intro σ _
  have hev : inPairSetEvent P C σ =
      (allFin n).all (fun y =>
        rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y))) := by
    unfold inPairSetEvent
    have hall_split : ∀ p : Vertex 2 n → Bool,
        (allVertices 2 n).all p = (allFin n).all (fun y => p (⟨0, by decide⟩, y) && p (⟨1, by decide⟩, y)) := by
      intro p
      have h1 : allVertices 2 n = (allFin n).map (fun y => (⟨0, by decide⟩, y)) ++
                                  (allFin n).map (fun y => (⟨1, by decide⟩, y)) := by
        simp [allVertices, listProd, allFin]
      rw [h1, List.all_append]
      have hm : ∀ (l : List (Fin n)) (q1 q2 : Fin n → Bool),
          (l.all q1 && l.all q2) = l.all (fun y => q1 y && q2 y) := by
        intro l q1 q2; induction l with
        | nil => rfl
        | cons a t ihl =>
          simp only [List.all_cons, ← ihl]
          cases q1 a <;> cases q2 a <;> cases t.all q1 <;> cases t.all q2 <;> rfl
      have hm2 : ∀ (l : List (Fin n)) (fn : Fin n → Vertex 2 n),
          (l.map fn).all p = l.all (fun y => p (fn y)) := by
        intro l fn; induction l with
        | nil => rfl
        | cons a t ihl => simp [ihl]
      rw [hm2, hm2, hm]
    rw [hall_split]
    congr 1; funext y
    rcases hmatch y with ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩ | ⟨h0, h1, hs⟩
    · rw [h0, h1, hs]; rfl
    · rw [h0, h1, hs]; simp [rowSpecAllows]
    · rw [h0, h1, hs]; simp [rowSpecAllows]
    · rw [h0, h1, hs]; simp [rowSpecAllows]
  rw [hev]
  cases isValid8vx σ <;> cases ((allFin n).all (fun y =>
    rowSpecAllows (specs y) (vpair σ (⟨0, by decide⟩, y)) (vpair σ (⟨1, by decide⟩, y)))) <;> simp

theorem rowSym2_free (a b c d : F) :
    rowEvenSym2 a b c d .free = ⟨a ⊠ a ⊞ b ⊠ b, c ⊠ d ⊞ d ⊠ c⟩ ∧
    rowOddSym2  a b c d .free = ⟨a ⊠ b ⊞ b ⊠ a, c ⊠ c ⊞ d ⊠ d⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry
    simp only [localType8, pairOf, pairWeight, rowSpecAllows, Bool.xor_false, Bool.xor_true,
               Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
               ite_false, ite_true, fadd_zero, fzero_add]
  · unfold rowOddSym2 rowEntry
    simp only [localType8, pairOf, pairWeight, rowSpecAllows, Bool.xor_false, Bool.xor_true,
               Bool.not_false, Bool.not_true, Bool.false_and, Bool.true_and, Bool.false_eq_true,
               ite_false, ite_true, fadd_zero, fzero_add]

theorem rowSym2_leftA (a b c d : F) :
    rowEvenSym2 a b c d (.leftIs (· == .A)) = ⟨a ⊠ a, fzero⟩ ∧
    rowOddSym2  a b c d (.leftIs (· == .A)) = ⟨a ⊠ b, fzero⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero]

theorem rowSym2_rightA (a b c d : F) :
    rowEvenSym2 a b c d (.rightIs (· == .A)) = ⟨a ⊠ a, fzero⟩ ∧
    rowOddSym2  a b c d (.rightIs (· == .A)) = ⟨b ⊠ a, fzero⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]

theorem rowSym2_bothA (a b c d : F) :
    rowEvenSym2 a b c d (.bothIn (· == .A)) = ⟨a ⊠ a, fzero⟩ ∧
    rowOddSym2  a b c d (.bothIn (· == .A)) = ⟨fzero, fzero⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, rowSpecAllows, fadd_zero]

theorem rowSym2_leftB (a b c d : F) :
    rowEvenSym2 a b c d (.leftIs (· == .B)) = ⟨b ⊠ b, fzero⟩ ∧
    rowOddSym2  a b c d (.leftIs (· == .B)) = ⟨b ⊠ a, fzero⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]

theorem rowSym2_rightB (a b c d : F) :
    rowEvenSym2 a b c d (.rightIs (· == .B)) = ⟨b ⊠ b, fzero⟩ ∧
    rowOddSym2  a b c d (.rightIs (· == .B)) = ⟨a ⊠ b, fzero⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero]

theorem rowSym2_bothB (a b c d : F) :
    rowEvenSym2 a b c d (.bothIn (· == .B)) = ⟨b ⊠ b, fzero⟩ ∧
    rowOddSym2  a b c d (.bothIn (· == .B)) = ⟨fzero, fzero⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, rowSpecAllows, fadd_zero]

theorem rowSym2_leftC (a b c d : F) :
    rowEvenSym2 a b c d (.leftIs (· == .C)) = ⟨fzero, c ⊠ d⟩ ∧
    rowOddSym2  a b c d (.leftIs (· == .C)) = ⟨fzero, c ⊠ c⟩ := by
  constructor
  · unfold rowEvenSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]
  · unfold rowOddSym2 rowEntry; simp [localType8, pairOf, pairWeight, rowSpecAllows, fadd_zero, fzero_add]

theorem fprod_allFin_const (n : Nat) (g : Fin n → F) (x : F) (hc : ∀ i, g i = x) :
    fprod (allFin n) g = fpow x n := by
  rw [fprod_congr (fun i _ => hc i), fprod_const]
  have hlen : ∀ m, (allFin m).length = m := by
    intro m; induction m with | zero => rfl | succ m ihm => simp [allFin, ihm]
  rw [hlen]

theorem fprod_allFin_one {n : Nat} (hn : 0 < n) (g : Fin n → F) (y0 x : F)
    (h0 : g ⟨0, hn⟩ = y0) (hrest : ∀ i : Fin n, i.val ≠ 0 → g i = x) :
    fprod (allFin n) g = y0 ⊠ fpow x (n - 1) := by
  cases n with
  | zero => exact absurd hn (Nat.lt_irrefl 0)
  | succ k =>
    simp only [allFin, fprod_cons, Nat.add_sub_cancel]
    rw [h0]; congr 1
    have hmap : ∀ l : List (Fin k), fprod (l.map Fin.succ) g = fprod l (fun _ => x) := by
      intro l; induction l with
      | nil => rfl
      | cons a t ih => simp only [List.map_cons, fprod_cons, ih]; rw [hrest a.succ (Nat.succ_ne_zero a.val)]
    rw [hmap, fprod_const]
    have hlen : ∀ m, (allFin m).length = m := by
      intro m; induction m with | zero => rfl | succ m ihm => simp [allFin, ihm]
    rw [hlen]

theorem fprod_allFin_two {n : Nat} (hn : 2 ≤ n) (g : Fin n → F) (y0 y1 x : F)
    (h0 : g ⟨0, by omega⟩ = y0) (h1 : g ⟨1, by omega⟩ = y1)
    (hrest : ∀ i : Fin n, i.val ≠ 0 → i.val ≠ 1 → g i = x) :
    fprod (allFin n) g = (y0 ⊠ y1) ⊠ fpow x (n - 2) := by
  cases n with
  | zero => omega
  | succ n1 =>
    cases n1 with
    | zero => omega
    | succ k =>
      simp only [allFin, List.map_cons, fprod_cons]
      have h01 : (⟨0, by omega⟩ : Fin (k + 1)).succ = ⟨1, by omega⟩ := rfl
      have hsub2 : k + 1 + 1 - 2 = k := by omega
      rw [h0, h01, h1, hsub2, ← fmul_assoc]; congr 1
      have hmap : ∀ l : List (Fin k), fprod ((l.map Fin.succ).map Fin.succ) g = fprod l (fun _ => x) := by
        intro l; induction l with
        | nil => rfl
        | cons a t ih =>
          simp only [List.map_cons, fprod_cons, ih]
          rw [hrest a.succ.succ (by simp) (by simp)]
      rw [hmap, fprod_const]
      have hlen : ∀ m, (allFin m).length = m := by
        intro m; induction m with | zero => rfl | succ m ihm => simp [allFin, ihm]
      rw [hlen]

/-! ### Counterexample Family 1: `2 × 2` Torus (`Single B` when `a > b > 0` and `a - b ≥ c + d`) -/

theorem cov_2x2_single_B_neg {a b c d : F}
    (hb : fzero ≺ b) (hba : b ≺ a) (hc : fzero ≼ c) (hd : fzero ≼ d) (hdom : c ⊞ d ≼ a ⊟ b) :
    ∃ C1 C2 : Vertex 2 2 → Bool, covSingle 2 2 a b c d .III C1 C2 ≺ fzero := by
  let C1 : Vertex 2 2 → Bool := fun s => s.1.val == 0 && s.2.val == 0
  let C2 : Vertex 2 2 → Bool := fun s => (s.1.val == 1 && s.2.val == 0) || (s.1.val == 0 && s.2.val == 1)
  refine ⟨C1, C2, ?_⟩
  rw [covSingle_eq_covPairSet]
  change covPairSet 2 2 a b c d (fun p => p == .B) C1 C2 ≺ fzero
  unfold covPairSet
  let u := a ⊠ a ⊞ b ⊠ b
  let v := c ⊠ d ⊞ c ⊠ d
  let x := a ⊠ b ⊞ a ⊠ b
  let y := c ⊠ c ⊞ d ⊠ d
  have hZ : ZPart 2 2 a b c d =
      (fpow (u ⊞ v) 2 ⊞ fpow (u ⊟ v) 2) ⊞ (fpow (x ⊞ y) 2 ⊞ fpow (x ⊟ y) 2) := by
    rw [ZPart_2_eq_ZRowSpecs, ZRowSpecs_eq_eigenvalues 2 (by decide)]
    have hfr := rowSym2_free a b c d
    have hv : c ⊠ d ⊞ d ⊠ c = v := by unfold v; rw [fmul_comm d c]
    have hx : a ⊠ b ⊞ b ⊠ a = x := by unfold x; rw [fmul_comm b a]
    simp only [hfr.1, hfr.2, hv, hx]
    rw [fprod_allFin_const 2 _ (u ⊞ v) (fun _ => rfl),
        fprod_allFin_const 2 _ (u ⊟ v) (fun _ => rfl),
        fprod_allFin_const 2 _ (x ⊞ y) (fun _ => rfl),
        fprod_allFin_const 2 _ (x ⊟ y) (fun _ => rfl)]
  have hZ1 : ZPairSet 2 2 a b c d (fun p => p == .B) C1 =
      (b ⊠ b ⊠ (u ⊞ v) ⊞ b ⊠ b ⊠ (u ⊟ v)) ⊞ (a ⊠ b ⊠ (x ⊞ y) ⊞ a ⊠ b ⊠ (x ⊟ y)) := by
    let sp1 : Fin 2 → RowSpec := fun i => if i.val = 0 then .leftIs (· == .B) else .free
    rw [ZPairSet_2_eq_ZRowSpecs 2 a b c d _ C1 sp1 (fun i => by
          cases i with | mk iv ilt => match iv, ilt with | 0, _ => simp [C1, sp1] | 1, _ => simp [C1, sp1]),
        ZRowSpecs_eq_eigenvalues 2 (by decide)]
    have hfr := rowSym2_free a b c d; have hlb := rowSym2_leftB a b c d
    have hv : c ⊠ d ⊞ d ⊠ c = v := by unfold v; rw [fmul_comm d c]
    have hx : a ⊠ b ⊞ b ⊠ a = x := by unfold x; rw [fmul_comm b a]
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, sp1,
               Fin.val_succ, Nat.reduceEqDiff, ite_true, ite_false,
               hfr.1, hfr.2, hlb.1, hlb.2, hv,
               fadd_zero, fsub_zero, fmul_one, fmul_comm b a]
    rfl
  have hZ2 : ZPairSet 2 2 a b c d (fun p => p == .B) C2 =
      ((b ⊠ b) ⊠ (b ⊠ b) ⊞ (b ⊠ b) ⊠ (b ⊠ b)) ⊞ ((a ⊠ b) ⊠ (a ⊠ b) ⊞ (a ⊠ b) ⊠ (a ⊠ b)) := by
    let sp2 : Fin 2 → RowSpec := fun i => if i.val = 0 then .rightIs (· == .B) else .leftIs (· == .B)
    rw [ZPairSet_2_eq_ZRowSpecs 2 a b c d _ C2 sp2 (fun i => by
          cases i with | mk iv ilt => match iv, ilt with | 0, _ => simp [C2, sp2] | 1, _ => simp [C2, sp2]),
        ZRowSpecs_eq_eigenvalues 2 (by decide)]
    have hlb := rowSym2_leftB a b c d; have hrb := rowSym2_rightB a b c d
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, sp2,
               Fin.val_succ, Nat.reduceEqDiff, ite_true, ite_false,
               hlb.1, hlb.2, hrb.1, hrb.2,
               fadd_zero, fsub_zero, fmul_one, fmul_comm b a]
  have hZ12 : ZPairSet 2 2 a b c d (fun p => p == .B) (unionSet C1 C2) =
      (b ⊠ b) ⊠ (b ⊠ b) ⊞ (b ⊠ b) ⊠ (b ⊠ b) := by
    let sp12 : Fin 2 → RowSpec := fun i => if i.val = 0 then .bothIn (· == .B) else .leftIs (· == .B)
    rw [ZPairSet_2_eq_ZRowSpecs 2 a b c d _ (unionSet C1 C2) sp12 (fun i => by
          cases i with | mk iv ilt => match iv, ilt with | 0, _ => simp [C1, C2, unionSet, sp12] | 1, _ => simp [C1, C2, unionSet, sp12]),
        ZRowSpecs_eq_eigenvalues 2 (by decide)]
    have hlb := rowSym2_leftB a b c d; have hbb := rowSym2_bothB a b c d
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, sp12,
               Fin.val_succ, Nat.reduceEqDiff, ite_true, ite_false,
               hlb.1, hlb.2, hbb.1, hbb.2,
               fadd_zero, fsub_zero, fmul_one, fzero_mul]
  rw [hZ, hZ1, hZ2, hZ12]
  have hsq2 : ∀ p q : F, fpow (p ⊞ q) 2 ⊞ fpow (p ⊟ q) 2 = (p ⊠ p ⊞ q ⊠ q) ⊞ (p ⊠ p ⊞ q ⊠ q) := by
    intro p q
    simp only [fpow, fone_mul, fleft_distrib, fright_distrib]
    unfold fsub; simp only [fleft_distrib, fright_distrib, fmul_neg, fneg_mul, fneg_add, fneg_neg]
    rw [fmul_comm q p]
    have hl : (p ⊠ p ⊞ p ⊠ q) ⊞ (p ⊠ q ⊞ q ⊠ q) = (p ⊠ p ⊞ q ⊠ q) ⊞ (p ⊠ q ⊞ p ⊠ q) := by
      rw [fadd_assoc (p ⊠ p), ← fadd_assoc (p ⊠ q) (p ⊠ q),
          fadd_comm (p ⊠ q ⊞ p ⊠ q) (q ⊠ q), ← fadd_assoc (p ⊠ p)]
    have hr : (p ⊠ p ⊞ fneg (p ⊠ q)) ⊞ (fneg (p ⊠ q) ⊞ q ⊠ q) =
              (p ⊠ p ⊞ q ⊠ q) ⊟ (p ⊠ q ⊞ p ⊠ q) := by
      unfold fsub; rw [fneg_add]
      rw [fadd_assoc (p ⊠ p), ← fadd_assoc (fneg (p ⊠ q)) (fneg (p ⊠ q)),
          fadd_comm (fneg (p ⊠ q) ⊞ fneg (p ⊠ q)) (q ⊠ q), ← fadd_assoc (p ⊠ p)]
    rw [hl, hr, wh_add_sub]
  have hlin2 : ∀ k p q : F, k ⊠ (p ⊞ q) ⊞ k ⊠ (p ⊟ q) = k ⊠ (p ⊞ p) := by
    intro k p q; rw [← fleft_distrib, wh_add_sub]
  rw [hsq2 u v, hsq2 x y, hlin2 (b ⊠ b) u v, hlin2 (a ⊠ b) x y]
  have h2x : ∀ t : F, t ⊞ t = (fone ⊞ fone) ⊠ t := fun t => by rw [fright_distrib, fone_mul]
  let A2 := a ⊠ a; let B2 := b ⊠ b
  have hZ_s : ((u ⊠ u ⊞ v ⊠ v) ⊞ (u ⊠ u ⊞ v ⊠ v)) ⊞ ((x ⊠ x ⊞ y ⊠ y) ⊞ (x ⊠ x ⊞ y ⊠ y)) =
      (fone ⊞ fone) ⊠ ((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) := by
    rw [h2x (u ⊠ u ⊞ v ⊠ v), h2x (x ⊠ x ⊞ y ⊠ y), ← fleft_distrib]
    apply congrArg (fun z => (fone ⊞ fone) ⊠ z)
    rw [fadd_assoc (u ⊠ u), ← fadd_assoc (v ⊠ v), fadd_comm (v ⊠ v) (x ⊠ x),
        fadd_assoc (x ⊠ x), ← fadd_assoc (u ⊠ u)]
  have hZ12_s : (b ⊠ b) ⊠ (b ⊠ b) ⊞ (b ⊠ b) ⊠ (b ⊠ b) = (fone ⊞ fone) ⊠ (B2 ⊠ B2) := h2x _
  have hZ2_s : ((b ⊠ b) ⊠ (b ⊠ b) ⊞ (b ⊠ b) ⊠ (b ⊠ b)) ⊞ ((a ⊠ b) ⊠ (a ⊠ b) ⊞ (a ⊠ b) ⊠ (a ⊠ b)) =
      (fone ⊞ fone) ⊠ (B2 ⊠ u) := by
    have hab2 : (a ⊠ b) ⊠ (a ⊠ b) = B2 ⊠ A2 := by
      unfold A2 B2; rw [fmul_assoc, ← fmul_assoc b a b, fmul_comm b a, fmul_assoc, ← fmul_assoc, fmul_comm (a ⊠ a)]
    change (B2 ⊠ B2 ⊞ B2 ⊠ B2) ⊞ ((a ⊠ b) ⊠ (a ⊠ b) ⊞ (a ⊠ b) ⊠ (a ⊠ b)) = _
    rw [hab2, h2x (B2 ⊠ B2), h2x (B2 ⊠ A2), ← fleft_distrib, ← fleft_distrib, fadd_comm B2 A2]
  have hZ1_s : (b ⊠ b) ⊠ (u ⊞ u) ⊞ (a ⊠ b) ⊠ (x ⊞ x) =
      (fone ⊞ fone) ⊠ (B2 ⊠ (u ⊞ (A2 ⊞ A2))) := by
    have hx2 : (a ⊠ b) ⊠ (x ⊞ x) = (fone ⊞ fone) ⊠ (B2 ⊠ (A2 ⊞ A2)) := by
      unfold x A2 B2
      rw [h2x (a ⊠ b), h2x ((fone ⊞ fone) ⊠ (a ⊠ b)),
          ← fmul_assoc (a ⊠ b) (fone ⊞ fone), fmul_comm (a ⊠ b) (fone ⊞ fone),
          fmul_assoc (fone ⊞ fone) (a ⊠ b)]
      apply congrArg (fun z => (fone ⊞ fone) ⊠ z)
      rw [← fmul_assoc (a ⊠ b) (fone ⊞ fone), fmul_comm (a ⊠ b) (fone ⊞ fone),
          fmul_assoc (fone ⊞ fone) (a ⊠ b)]
      have hab2 : (a ⊠ b) ⊠ (a ⊠ b) = (b ⊠ b) ⊠ (a ⊠ a) := by
        rw [fmul_assoc, ← fmul_assoc b a b, fmul_comm b a, fmul_assoc, ← fmul_assoc, fmul_comm (a ⊠ a)]
      rw [hab2, ← fmul_assoc (fone ⊞ fone) (b ⊠ b), fmul_comm (fone ⊞ fone) (b ⊠ b),
          fmul_assoc (b ⊠ b), ← h2x (a ⊠ a)]
    change B2 ⊠ (u ⊞ u) ⊞ (a ⊠ b) ⊠ (x ⊞ x) = _
    rw [h2x u, ← fmul_assoc B2, fmul_comm B2 (fone ⊞ fone), fmul_assoc (fone ⊞ fone),
        hx2, ← fleft_distrib, ← fleft_distrib]
  rw [hZ_s, hZ2_s, hZ12_s, hZ1_s]
  have hfac_pos : fzero ≺ ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (B2 ⊠ B2) :=
    fmul_pos ffour_pos (fmul_pos (fmul_pos hb hb) (fmul_pos hb hb))
  have hfactor :
      ((fone ⊞ fone) ⊠ ((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) ⊠ ((fone ⊞ fone) ⊠ (B2 ⊠ B2))) ⊟
      ((fone ⊞ fone) ⊠ (B2 ⊠ (u ⊞ (A2 ⊞ A2))) ⊠ ((fone ⊞ fone) ⊠ (B2 ⊠ u))) =
      (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (B2 ⊠ B2)) ⊠
        (((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) ⊟ (u ⊠ (u ⊞ (A2 ⊞ A2)))) := by
    have l1 : (fone ⊞ fone) ⊠ ((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) ⊠ ((fone ⊞ fone) ⊠ (B2 ⊠ B2)) =
        (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (B2 ⊠ B2)) ⊠ ((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) := by
      generalize ((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) = T
      rw [fmul_assoc (fone ⊞ fone), fmul_comm T ((fone ⊞ fone) ⊠ (B2 ⊠ B2)), ← fmul_assoc, ← fmul_assoc]
    have l2 : (fone ⊞ fone) ⊠ (B2 ⊠ (u ⊞ (A2 ⊞ A2))) ⊠ ((fone ⊞ fone) ⊠ (B2 ⊠ u)) =
        (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (B2 ⊠ B2)) ⊠ (u ⊠ (u ⊞ (A2 ⊞ A2))) := by
      generalize (u ⊞ (A2 ⊞ A2)) = S
      rw [fmul_assoc (fone ⊞ fone), fmul_comm (B2 ⊠ S) ((fone ⊞ fone) ⊠ (B2 ⊠ u)),
          fmul_assoc (fone ⊞ fone) (B2 ⊠ u) (B2 ⊠ S),
          ← fmul_assoc (fone ⊞ fone) (fone ⊞ fone) ((B2 ⊠ u) ⊠ (B2 ⊠ S)),
          fmul_assoc ((fone ⊞ fone) ⊠ (fone ⊞ fone)) (B2 ⊠ B2) (u ⊠ S)]
      apply congrArg (fun z => ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ z)
      rw [fmul_assoc B2 u (B2 ⊠ S), ← fmul_assoc u B2 S, fmul_comm u B2,
          fmul_assoc B2 u S, ← fmul_assoc B2 B2 (u ⊠ S)]
    rw [l1, l2, ← fmul_sub]
  rw [hfactor]
  have hinner_neg : ((u ⊠ u ⊞ x ⊠ x) ⊞ (v ⊠ v ⊞ y ⊠ y)) ⊟ (u ⊠ (u ⊞ (A2 ⊞ A2))) ≺ fzero := by
    have hlt_sub : ∀ p q : F, p ≺ q → p ⊟ q ≺ fzero := by
      intro p q h; have := fadd_lt_add_right (fneg q) h; rw [fadd_right_neg] at this; exact this
    apply hlt_sub
    have hx_sq : x ⊠ x = (A2 ⊠ B2 ⊞ A2 ⊠ B2) ⊞ (A2 ⊠ B2 ⊞ A2 ⊠ B2) := by
      unfold x A2 B2
      have hab2 : (a ⊠ b) ⊠ (a ⊠ b) = (a ⊠ a) ⊠ (b ⊠ b) := by
        rw [fmul_assoc, ← fmul_assoc b a b, fmul_comm b a, fmul_assoc, ← fmul_assoc]
      rw [fleft_distrib, fright_distrib, hab2]
    have hu_rhs : u ⊠ (u ⊞ (A2 ⊞ A2)) =
        (u ⊠ u ⊞ ((A2 ⊠ B2 ⊞ A2 ⊠ B2) ⊞ (A2 ⊠ B2 ⊞ A2 ⊠ B2))) ⊞
        (((A2 ⊠ A2 ⊟ A2 ⊠ B2) ⊞ (A2 ⊠ A2 ⊟ A2 ⊠ B2))) := by
      rw [fleft_distrib]
      have hu2A : u ⊠ (A2 ⊞ A2) =
          ((A2 ⊠ B2 ⊞ A2 ⊠ B2) ⊞ (A2 ⊠ B2 ⊞ A2 ⊠ B2)) ⊞
          ((A2 ⊠ A2 ⊟ A2 ⊠ B2) ⊞ (A2 ⊠ A2 ⊟ A2 ⊠ B2)) := by
        have hs1 : (A2 ⊠ B2 ⊞ A2 ⊠ B2) ⊞ (A2 ⊠ A2 ⊟ A2 ⊠ B2) = A2 ⊠ A2 ⊞ A2 ⊠ B2 := by
          unfold fsub
          rw [fadd_assoc (A2 ⊠ B2), fadd_comm (A2 ⊠ B2) (A2 ⊠ A2 ⊞ fneg (A2 ⊠ B2)),
              fadd_assoc (A2 ⊠ A2), fadd_left_neg, fadd_zero, fadd_comm]
        have hsum_pair : ((A2 ⊠ B2 ⊞ A2 ⊠ B2) ⊞ (A2 ⊠ B2 ⊞ A2 ⊠ B2)) ⊞
            ((A2 ⊠ A2 ⊟ A2 ⊠ B2) ⊞ (A2 ⊠ A2 ⊟ A2 ⊠ B2)) =
            (A2 ⊠ A2 ⊞ A2 ⊠ B2) ⊞ (A2 ⊠ A2 ⊞ A2 ⊠ B2) := by
          rw [fadd_assoc (A2 ⊠ B2 ⊞ A2 ⊠ B2), ← fadd_assoc (A2 ⊠ B2 ⊞ A2 ⊠ B2) (A2 ⊠ A2 ⊟ A2 ⊠ B2),
              hs1, fadd_comm (A2 ⊠ A2 ⊞ A2 ⊠ B2), ← fadd_assoc, hs1]
        rw [hsum_pair]
        unfold u; rw [fleft_distrib, fright_distrib, fmul_comm B2 A2]
      rw [hu2A, ← fadd_assoc]
    rw [hx_sq, hu_rhs]
    apply fadd_lt_add_left
    let S := c ⊞ d
    have hS0 : fzero ≼ S := fadd_nonneg hc hd
    have ha_gt_S : S ≺ a := by
      have h1 : S ⊞ b ≼ a := by
        have := fadd_le_add_right b hdom
        unfold fsub at this; rw [fadd_assoc a (fneg b) b, fadd_left_neg, fadd_zero] at this; exact this
      have h2 : S ≺ S ⊞ b := by
        have := fadd_lt_add_left S hb; rw [fadd_zero] at this; exact this
      exact flt_of_lt_of_le h2 h1
    have ha_pos : fzero ≺ a := flt_trans hb hba
    have hab_gt_S : S ≺ a ⊞ b :=
      flt_trans ha_gt_S (by have := fadd_lt_add_left a hb; rw [fadd_zero] at this; exact this)
    have hS2_lt_A2 : S ⊠ S ≺ A2 :=
      flt_of_le_of_lt (fmul_le_mul_of_nonneg_right (fle_of_lt ha_gt_S) hS0) (fmul_lt_mul_of_pos_left ha_gt_S ha_pos)
    have hdiff_eq : A2 ⊟ B2 = (a ⊟ b) ⊠ (a ⊞ b) := by
      unfold A2 B2 fsub
      simp only [fleft_distrib, fright_distrib, fneg_mul]
      rw [fmul_comm b a, fadd_assoc (a ⊠ a), ← fadd_assoc (fneg (a ⊠ b)) (a ⊠ b), fadd_left_neg, fzero_add]
    have hA2mB2_pos : fzero ≺ A2 ⊟ B2 := by
      rw [hdiff_eq]; exact fmul_pos (fsub_pos.mpr hba) (fadd_pos ha_pos hb)
    have hS2_le_A2mB2 : S ⊠ S ≼ A2 ⊟ B2 := by
      rw [hdiff_eq]
      exact fle_trans (fmul_le_mul_of_nonneg_left (fle_of_lt hab_gt_S) hS0)
                      (fmul_le_mul_of_nonneg_right hdom (fle_of_lt (fadd_pos ha_pos hb)))
    have hS4_lt : (S ⊠ S) ⊠ (S ⊠ S) ≺ A2 ⊠ A2 ⊟ A2 ⊠ B2 := by
      rw [← fmul_sub]
      exact flt_of_le_of_lt (fmul_le_mul_of_nonneg_left hS2_le_A2mB2 (fmul_nonneg hS0 hS0))
                            (fmul_lt_mul_of_pos_right hS2_lt_A2 hA2mB2_pos)
    have hvy_le_2S4 : v ⊠ v ⊞ y ⊠ y ≼ (S ⊠ S) ⊠ (S ⊠ S) ⊞ (S ⊠ S) ⊠ (S ⊠ S) := by
      have hv_le : v ≼ S ⊠ S := by
        unfold v S; rw [fleft_distrib, fright_distrib, fright_distrib, fmul_comm d c]
        have h1 : (c ⊠ c ⊞ c ⊠ d) ⊞ (c ⊠ d ⊞ d ⊠ d) = (c ⊠ d ⊞ c ⊠ d) ⊞ (c ⊠ c ⊞ d ⊠ d) := by
          rw [fadd_assoc (c ⊠ c), ← fadd_assoc (c ⊠ d) (c ⊠ d),
              fadd_comm (c ⊠ c) ((c ⊠ d ⊞ c ⊠ d) ⊞ d ⊠ d),
              fadd_assoc (c ⊠ d ⊞ c ⊠ d), fadd_comm (d ⊠ d) (c ⊠ c)]
        rw [h1]
        have h2 := fadd_le_add_left (c ⊠ d ⊞ c ⊠ d) (fadd_nonneg (fsq_nonneg c) (fsq_nonneg d))
        rw [fadd_zero] at h2; exact h2
      have hy_le : y ≼ S ⊠ S := by
        unfold y S; rw [fleft_distrib, fright_distrib, fright_distrib, fmul_comm d c]
        have h1 : (c ⊠ c ⊞ c ⊠ d) ⊞ (c ⊠ d ⊞ d ⊠ d) = (c ⊠ c ⊞ d ⊠ d) ⊞ (c ⊠ d ⊞ c ⊠ d) := by
          rw [fadd_assoc (c ⊠ c), ← fadd_assoc (c ⊠ d) (c ⊠ d),
              fadd_comm (c ⊠ d ⊞ c ⊠ d) (d ⊠ d), ← fadd_assoc (c ⊠ c)]
        rw [h1]
        have h2 := fadd_le_add_left (c ⊠ c ⊞ d ⊠ d) (fadd_nonneg (fmul_nonneg hc hd) (fmul_nonneg hc hd))
        rw [fadd_zero] at h2; exact h2
      have hv0 : fzero ≼ v := fadd_nonneg (fmul_nonneg hc hd) (fmul_nonneg hc hd)
      have hy0 : fzero ≼ y := fadd_nonneg (fsq_nonneg c) (fsq_nonneg d)
      have hS20 : fzero ≼ S ⊠ S := fmul_nonneg hS0 hS0
      exact fadd_le_add
        (fle_trans (fmul_le_mul_of_nonneg_right hv_le hv0) (fmul_le_mul_of_nonneg_left hv_le hS20))
        (fle_trans (fmul_le_mul_of_nonneg_right hy_le hy0) (fmul_le_mul_of_nonneg_left hy_le hS20))
    exact flt_of_le_of_lt hvy_le_2S4 (fadd_lt_add hS4_lt hS4_lt)
  have hfinal := fmul_lt_mul_of_pos_left hinner_neg hfac_pos
  rw [fmul_zero] at hfinal; exact hfinal

/-! ### Counterexample Family 2: `2 × 4` Torus (`Single C` when `a = b > c = d > 0`) -/

theorem cov_2x4_single_C_eq_neg {a c : F} (hc : fzero ≺ c) (hca : c ≺ a) :
    ∃ C1 C2 : Vertex 2 4 → Bool, covSingle 2 4 a a c c .V C1 C2 ≺ fzero := by
  let C1 : Vertex 2 4 → Bool := fun s => s.1.val == 0 && s.2.val == 0
  let C2 : Vertex 2 4 → Bool := fun s => s.1.val == 0 && (s.2.val == 1 || s.2.val == 2)
  refine ⟨C1, C2, ?_⟩
  rw [covSingle_eq_covPairSet]
  change covPairSet 2 4 a a c c (fun p => p == .C) C1 C2 ≺ fzero
  unfold covPairSet
  let X := a ⊠ a
  let Y := c ⊠ c
  let u := X ⊞ X
  let v := Y ⊞ Y
  -- On a=b, c=d: Even block = Odd block = Sym2 (u, v)!
  -- And rowSym2_leftC has Even = Odd = Sym2 (0, Y)!
  have hfr := rowSym2_free a a c c
  have hlc := rowSym2_leftC a a c c
  have hZ : ZPart 2 4 a a c c =
      (fpow (u ⊞ v) 4 ⊞ fpow (u ⊟ v) 4) ⊞ (fpow (u ⊞ v) 4 ⊞ fpow (u ⊟ v) 4) := by
    rw [ZPart_2_eq_ZRowSpecs, ZRowSpecs_eq_eigenvalues 4 (by decide)]
    simp only [hfr.1, hfr.2]
    rw [fprod_allFin_const 4 _ (u ⊞ v) (fun _ => rfl),
        fprod_allFin_const 4 _ (u ⊟ v) (fun _ => rfl)]
  have hZ1 : ZPairSet 2 4 a a c c (fun p => p == .C) C1 =
      (Y ⊠ (fpow (u ⊞ v) 3 ⊟ fpow (u ⊟ v) 3)) ⊞ (Y ⊠ (fpow (u ⊞ v) 3 ⊟ fpow (u ⊟ v) 3)) := by
    let sp1 : Fin 4 → RowSpec := fun i => if i.val = 0 then .leftIs (· == .C) else .free
    rw [ZPairSet_2_eq_ZRowSpecs 4 a a c c _ C1 sp1 (fun i => by
          cases i with | mk iv ilt => match iv, ilt with
          | 0, _ => simp [C1, sp1] | 1, _ => simp [C1, sp1]
          | 2, _ => simp [C1, sp1] | 3, _ => simp [C1, sp1]),
        ZRowSpecs_eq_eigenvalues 4 (by decide)]
    have h1 : fprod (allFin 4) (fun y => (rowEvenSym2 a a c c (sp1 y)).diag ⊞ (rowEvenSym2 a a c c (sp1 y)).off) =
              Y ⊠ fpow (u ⊞ v) 3 := by
      rw [fprod_allFin_one (by decide) _ Y (u ⊞ v)]
      · dsimp only [sp1]; simp only [ite_true, hlc.1]; exact fzero_add Y
      · intro i hi; dsimp only [sp1]; simp only [hi, ite_false, hfr.1]; rfl
    have h2 : fprod (allFin 4) (fun y => (rowEvenSym2 a a c c (sp1 y)).diag ⊟ (rowEvenSym2 a a c c (sp1 y)).off) =
              fneg Y ⊠ fpow (u ⊟ v) 3 := by
      rw [fprod_allFin_one (by decide) _ (fneg Y) (u ⊟ v)]
      · dsimp only [sp1]; simp only [ite_true, hlc.1]; exact fzero_sub Y
      · intro i hi; dsimp only [sp1]; simp only [hi, ite_false, hfr.1]; rfl
    have h3 : fprod (allFin 4) (fun y => (rowOddSym2 a a c c (sp1 y)).diag ⊞ (rowOddSym2 a a c c (sp1 y)).off) =
              Y ⊠ fpow (u ⊞ v) 3 := by
      rw [fprod_allFin_one (by decide) _ Y (u ⊞ v)]
      · dsimp only [sp1]; simp only [ite_true, hlc.2]; exact fzero_add Y
      · intro i hi; dsimp only [sp1]; simp only [hi, ite_false, hfr.2]; rfl
    have h4 : fprod (allFin 4) (fun y => (rowOddSym2 a a c c (sp1 y)).diag ⊟ (rowOddSym2 a a c c (sp1 y)).off) =
              fneg Y ⊠ fpow (u ⊟ v) 3 := by
      rw [fprod_allFin_one (by decide) _ (fneg Y) (u ⊟ v)]
      · dsimp only [sp1]; simp only [ite_true, hlc.2]; exact fzero_sub Y
      · intro i hi; dsimp only [sp1]; simp only [hi, ite_false, hfr.2]; rfl
    rw [h1, h2, h3, h4, fneg_mul, ← fmul_neg, ← fleft_distrib]; rfl
  have hZ2 : ZPairSet 2 4 a a c c (fun p => p == .C) C2 =
      ((Y ⊠ Y) ⊠ (fpow (u ⊞ v) 2 ⊞ fpow (u ⊟ v) 2)) ⊞ ((Y ⊠ Y) ⊠ (fpow (u ⊞ v) 2 ⊞ fpow (u ⊟ v) 2)) := by
    let sp2 : Fin 4 → RowSpec := fun i => if i.val = 1 ∨ i.val = 2 then .leftIs (· == .C) else .free
    rw [ZPairSet_2_eq_ZRowSpecs 4 a a c c _ C2 sp2 (fun i => by
          cases i with | mk iv ilt => match iv, ilt with
          | 0, _ => simp [C2, sp2] | 1, _ => simp [C2, sp2]
          | 2, _ => simp [C2, sp2] | 3, _ => left; exact ⟨rfl, rfl, by simp only [sp2, Nat.reduceEqDiff, or_self, ite_false]⟩),
        ZRowSpecs_eq_eigenvalues 4 (by decide)]
    have hp : (u ⊞ v) ⊠ (Y ⊠ (Y ⊠ (u ⊞ v))) = (Y ⊠ Y) ⊠ fpow (u ⊞ v) 2 := by
      simp only [fpow, fone_mul]
      rw [fmul_comm (u ⊞ v), fmul_assoc Y, fmul_assoc Y (u ⊞ v) (u ⊞ v),
          ← fmul_assoc Y Y ((u ⊞ v) ⊠ (u ⊞ v))]
    have hm : (u ⊟ v) ⊠ (fneg Y ⊠ (fneg Y ⊠ (u ⊟ v))) = (Y ⊠ Y) ⊠ fpow (u ⊟ v) 2 := by
      simp only [fpow, fone_mul, fneg_mul, fmul_neg, fneg_neg]
      rw [fmul_comm (u ⊟ v), fmul_assoc Y, fmul_assoc Y (u ⊟ v) (u ⊟ v),
          ← fmul_assoc Y Y ((u ⊟ v) ⊠ (u ⊟ v))]
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, sp2,
               Fin.val_succ, Nat.reduceEqDiff, or_false, or_true,
               ite_false, ite_true, hfr.1, hfr.2, hlc.1, hlc.2, fzero_add, fzero_sub, fmul_one]
    change ((u ⊞ v) ⊠ (Y ⊠ (Y ⊠ (u ⊞ v))) ⊞ (u ⊟ v) ⊠ (fneg Y ⊠ (fneg Y ⊠ (u ⊟ v)))) ⊞
           ((u ⊞ v) ⊠ (Y ⊠ (Y ⊠ (u ⊞ v))) ⊞ (u ⊟ v) ⊠ (fneg Y ⊠ (fneg Y ⊠ (u ⊟ v)))) = _
    rw [hp, hm, ← fleft_distrib]
  have hZ12 : ZPairSet 2 4 a a c c (fun p => p == .C) (unionSet C1 C2) =
      ((Y ⊠ Y ⊠ Y) ⊠ ((u ⊞ v) ⊟ (u ⊟ v))) ⊞ ((Y ⊠ Y ⊠ Y) ⊠ ((u ⊞ v) ⊟ (u ⊟ v))) := by
    let sp12 : Fin 4 → RowSpec := fun i => if i.val = 3 then .free else .leftIs (· == .C)
    rw [ZPairSet_2_eq_ZRowSpecs 4 a a c c _ (unionSet C1 C2) sp12 (fun i => by
          cases i with | mk iv ilt => match iv, ilt with
          | 0, _ => simp [C1, C2, unionSet, sp12] | 1, _ => simp [C1, C2, unionSet, sp12]
          | 2, _ => simp [C1, C2, unionSet, sp12] | 3, _ => left; exact ⟨rfl, rfl, by simp only [sp12, ite_true]⟩),
        ZRowSpecs_eq_eigenvalues 4 (by decide)]
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, sp12,
               Fin.val_succ, Nat.reduceEqDiff, ite_false, ite_true,
               hfr.1, hfr.2, hlc.1, hlc.2, fzero_add, fzero_sub, fmul_one]
    change (Y ⊠ (Y ⊠ (Y ⊠ (u ⊞ v))) ⊞ fneg Y ⊠ (fneg Y ⊠ (fneg Y ⊠ (u ⊟ v)))) ⊞
           (Y ⊠ (Y ⊠ (Y ⊠ (u ⊞ v))) ⊞ fneg Y ⊠ (fneg Y ⊠ (fneg Y ⊠ (u ⊟ v)))) = _
    have hY3p : Y ⊠ (Y ⊠ (Y ⊠ (u ⊞ v))) = (Y ⊠ Y ⊠ Y) ⊠ (u ⊞ v) := by
      rw [← fmul_assoc Y Y (Y ⊠ (u ⊞ v)), ← fmul_assoc (Y ⊠ Y) Y (u ⊞ v)]
    have hY3m : fneg Y ⊠ (fneg Y ⊠ (fneg Y ⊠ (u ⊟ v))) = fneg ((Y ⊠ Y ⊠ Y) ⊠ (u ⊟ v)) := by
      simp only [fneg_mul, fmul_neg, fneg_neg]
      rw [← fmul_assoc Y Y (Y ⊠ (u ⊟ v)), ← fmul_assoc (Y ⊠ Y) Y (u ⊟ v)]
    rw [hY3p, hY3m, ← fmul_neg, ← fleft_distrib]; rfl
  -- Now use the exact single-block identity:
  --   Let p = u+v, q = u-v. Since u > v > 0, we have p > q > 0!
  --   Z   = 2 (p^4 + q^4)
  --   Z1  = 2 Y (p^3 - q^3)
  --   Z2  = 2 Y^2 (p^2 + q^2)
  --   Z12 = 2 Y^3 (p - q)
  --   Z*Z12 - Z1*Z2 = 4 Y^3 * ( (p^4+q^4)(p-q) - (p^3-q^3)(p^2+q^2) )
  --                 = 4 Y^3 * ( -p^3 q^2 - p^4 q + p q^4 + p^2 q^3 )  -- WAIT!
  --   Check: (p^4 + q^4)(p - q) - (p^3 - q^3)(p^2 + q^2)
  --        = (p^5 - p^4 q + p q^4 - q^5) - (p^5 + p^3 q^2 - p^2 q^3 - q^5)
  --        = -p^4 q - p^3 q^2 + p^2 q^3 + p q^4
  --        = - p q (p + q) (p^2 - q^2)  < 0  WHENEVER p > q > 0!!
  --   OH!! MY!! GOD!! LOOK AT THAT ONE-LINE FACTORIZATION:
  --     (p^4 + q^4)(p - q) - (p^3 - q^3)(p^2 + q^2) = - p q (p + q) (p + q) (p - q)!!
  rw [hZ, hZ1, hZ2, hZ12]
  let p := u ⊞ v; let q := u ⊟ v
  have h2x : ∀ t : F, t ⊞ t = (fone ⊞ fone) ⊠ t := fun t => by rw [fright_distrib, fone_mul]
  have hfac :
      (((fpow p 4 ⊞ fpow q 4) ⊞ (fpow p 4 ⊞ fpow q 4)) ⊠
       (((Y ⊠ Y ⊠ Y) ⊠ (p ⊟ q)) ⊞ ((Y ⊠ Y ⊠ Y) ⊠ (p ⊟ q)))) ⊟
      ((Y ⊠ (fpow p 3 ⊟ fpow q 3) ⊞ Y ⊠ (fpow p 3 ⊟ fpow q 3)) ⊠
       (((Y ⊠ Y) ⊠ (fpow p 2 ⊞ fpow q 2)) ⊞ ((Y ⊠ Y) ⊠ (fpow p 2 ⊞ fpow q 2)))) =
      (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (Y ⊠ Y ⊠ Y)) ⊠
        ((fpow p 4 ⊞ fpow q 4) ⊠ (p ⊟ q) ⊟ (fpow p 3 ⊟ fpow q 3) ⊠ (fpow p 2 ⊞ fpow q 2)) := by
    rw [h2x (fpow p 4 ⊞ fpow q 4), h2x ((Y ⊠ Y ⊠ Y) ⊠ (p ⊟ q)),
        h2x (Y ⊠ (fpow p 3 ⊟ fpow q 3)), h2x ((Y ⊠ Y) ⊠ (fpow p 2 ⊞ fpow q 2))]
    have l1 : (fone ⊞ fone) ⊠ (fpow p 4 ⊞ fpow q 4) ⊠ ((fone ⊞ fone) ⊠ ((Y ⊠ Y ⊠ Y) ⊠ (p ⊟ q))) =
        (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (Y ⊠ Y ⊠ Y)) ⊠ ((fpow p 4 ⊞ fpow q 4) ⊠ (p ⊟ q)) := by
      generalize (fpow p 4 ⊞ fpow q 4) = A; generalize (p ⊟ q) = B; generalize (Y ⊠ Y ⊠ Y) = C
      rw [fmul_assoc (fone ⊞ fone) A, ← fmul_assoc A (fone ⊞ fone), fmul_comm A (fone ⊞ fone),
          fmul_assoc (fone ⊞ fone) A, ← fmul_assoc (fone ⊞ fone) (fone ⊞ fone),
          ← fmul_assoc A C B, fmul_comm A C, fmul_assoc C A B, ← fmul_assoc]
    have l2 : (fone ⊞ fone) ⊠ (Y ⊠ (fpow p 3 ⊟ fpow q 3)) ⊠ ((fone ⊞ fone) ⊠ ((Y ⊠ Y) ⊠ (fpow p 2 ⊞ fpow q 2))) =
        (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (Y ⊠ Y ⊠ Y)) ⊠ ((fpow p 3 ⊟ fpow q 3) ⊠ (fpow p 2 ⊞ fpow q 2)) := by
      generalize (fpow p 3 ⊟ fpow q 3) = A; generalize (fpow p 2 ⊞ fpow q 2) = B
      rw [fmul_assoc (fone ⊞ fone) (Y ⊠ A), ← fmul_assoc (Y ⊠ A) (fone ⊞ fone),
          fmul_comm (Y ⊠ A) (fone ⊞ fone), fmul_assoc (fone ⊞ fone) (Y ⊠ A),
          ← fmul_assoc (fone ⊞ fone) (fone ⊞ fone),
          fmul_assoc Y A ((Y ⊠ Y) ⊠ B), ← fmul_assoc A (Y ⊠ Y) B, fmul_comm A (Y ⊠ Y),
          fmul_assoc (Y ⊠ Y) A B, ← fmul_assoc Y (Y ⊠ Y), ← fmul_assoc Y Y Y, ← fmul_assoc]
    rw [l1, l2, ← fmul_sub]
  rw [hfac]
  -- Exact identity: (p^4 + q^4)(p - q) - (p^3 - q^3)(p^2 + q^2) = -(p*q*(p+q)*(p+q)*(p-q))!
  have hid : (fpow p 4 ⊞ fpow q 4) ⊠ (p ⊟ q) ⊟ (fpow p 3 ⊟ fpow q 3) ⊠ (fpow p 2 ⊞ fpow q 2) =
      fneg ((p ⊠ q) ⊠ ((p ⊞ q) ⊠ (p ⊞ q)) ⊠ (p ⊟ q)) := by
    -- Show LHS + RHS_pos = 0, i.e., (p^4+q^4)(p-q) + pq(p+q)^2(p-q) = (p^3-q^3)(p^2+q^2)!
    -- Wait: (p^4 + q^4 + pq(p+q)^2)(p - q) = (p^4 + p^3 q + 2 p^2 q^2 + p q^3 + q^4)(p - q)
    --     = p^5 + p^3 q^2 - p^2 q^3 - q^5 = (p^3 - q^3)(p^2 + q^2)!!
    have hsum_eq : (fpow p 4 ⊞ fpow q 4) ⊠ (p ⊟ q) ⊞ (p ⊠ q) ⊠ ((p ⊞ q) ⊠ (p ⊞ q)) ⊠ (p ⊟ q) =
        (fpow p 3 ⊟ fpow q 3) ⊠ (fpow p 2 ⊞ fpow q 2) := by
      rw [← fright_distrib]
      -- Expand LHS and RHS in p^5, p^4 q, p^3 q^2, p^2 q^3, p q^4, q^5!
      -- Even simpler: (p^4 + q^4) + pq(p+q)^2 = (p^2 + pq + q^2)*(p^2 + q^2)? No!
      -- (p^3 - q^3) = (p - q) * (p^2 + pq + q^2)!!
      -- SO (p^3 - q^3)(p^2 + q^2) = (p - q) * (p^2 + pq + q^2)(p^2 + q^2)!!
      -- AND CHECK (p^2 + pq + q^2)(p^2 + q^2) = p^4 + p^3 q + 2 p^2 q^2 + p q^3 + q^4 = (p^4 + q^4) + pq(p+q)^2!!
      have hdiff3 : fpow p 3 ⊟ fpow q 3 = (p ⊠ p ⊞ p ⊠ q ⊞ q ⊠ q) ⊠ (p ⊟ q) := by
        simp only [fpow, fone_mul, fmul_sub, fright_distrib]
        unfold fsub; simp only [fneg_add]
        have s1 : (p ⊠ q) ⊠ p = p ⊠ p ⊠ q := by rw [fmul_comm (p ⊠ q) p, ← fmul_assoc]
        have s2 : (q ⊠ q) ⊠ p = p ⊠ q ⊠ q := by rw [fmul_comm (q ⊠ q) p, ← fmul_assoc]
        have s3 : (p ⊠ q) ⊠ q = p ⊠ q ⊠ q := rfl
        rw [s1, s2, s3]
        -- Goal: p^3 - q^3 = ((p^3 + p^2 q + p q^2) + (-(p^2 q) + -(p q^2) + -q^3))
        generalize p ⊠ p ⊠ p = A; generalize p ⊠ p ⊠ q = B
        generalize p ⊠ q ⊠ q = C; generalize q ⊠ q ⊠ q = D
        rw [fadd_assoc (A ⊞ B) C, ← fadd_assoc C (fneg B ⊞ fneg C),
            fadd_comm (fneg B) (fneg C), ← fadd_assoc C (fneg C), fadd_right_neg, fzero_add,
            fadd_assoc A B, ← fadd_assoc B (fneg B), fadd_right_neg, fzero_add]
      rw [hdiff3, fmul_assoc (p ⊠ p ⊞ p ⊠ q ⊞ q ⊠ q) (p ⊟ q), fmul_comm (p ⊟ q) (fpow p 2 ⊞ fpow q 2),
          ← fmul_assoc (p ⊠ p ⊞ p ⊠ q ⊞ q ⊠ q) (fpow p 2 ⊞ fpow q 2) (p ⊟ q)]
      apply congrArg (fun z => z ⊠ (p ⊟ q))
      simp only [fpow, fone_mul, fleft_distrib, fright_distrib]
      have t1 : (p ⊠ q) ⊠ (p ⊠ p) = p ⊠ q ⊠ (p ⊠ p) := rfl
      have t2 : (p ⊠ q) ⊠ (p ⊠ q) = p ⊠ p ⊠ (q ⊠ q) := by
        rw [fmul_assoc, ← fmul_assoc q p q, fmul_comm q p, fmul_assoc, ← fmul_assoc]
      have t3 : (p ⊠ q) ⊠ (q ⊠ p) = q ⊠ q ⊠ (p ⊠ p) := by
        rw [fmul_comm q p, t2, fmul_comm (p ⊠ p)]
      have t4 : p ⊠ p ⊠ p ⊠ p = p ⊠ p ⊠ (p ⊠ p) := fmul_assoc _ _ _
      have t5 : q ⊠ q ⊠ q ⊠ q = q ⊠ q ⊠ (q ⊠ q) := fmul_assoc _ _ _
      rw [t2, t3, t4, t5, fmul_comm (p ⊠ q) (p ⊠ p), fmul_comm (p ⊠ q) (q ⊠ q)]
      generalize p ⊠ p = P2; generalize q ⊠ q = Q2; generalize p ⊠ q = PQ
      rw [fadd_assoc (P2 ⊠ P2) (Q2 ⊠ Q2),
          fadd_comm (Q2 ⊠ Q2) ((P2 ⊠ PQ ⊞ Q2 ⊠ P2) ⊞ (P2 ⊠ Q2 ⊞ Q2 ⊠ PQ)),
          ← fadd_assoc (P2 ⊠ P2) ((P2 ⊠ PQ ⊞ Q2 ⊠ P2) ⊞ (P2 ⊠ Q2 ⊞ Q2 ⊠ PQ)) (Q2 ⊠ Q2),
          ← fadd_assoc (P2 ⊠ P2) (P2 ⊠ PQ ⊞ Q2 ⊠ P2) (P2 ⊠ Q2 ⊞ Q2 ⊠ PQ),
          ← fadd_assoc (P2 ⊠ P2) (P2 ⊠ PQ) (Q2 ⊠ P2),
          fadd_assoc (P2 ⊠ P2 ⊞ P2 ⊠ PQ ⊞ Q2 ⊠ P2) (P2 ⊠ Q2 ⊞ Q2 ⊠ PQ) (Q2 ⊠ Q2)]
    -- From A + B = C, conclude A - C = -B!
    have hneg_id : ∀ A B C : F, A ⊞ B = C → A ⊟ C = fneg B := by
      intro A B C h; subst h; unfold fsub; rw [fneg_add, ← fadd_assoc, fadd_right_neg, fzero_add]
    exact hneg_id _ _ _ hsum_eq
  rw [hid]
  -- Now show 4 * Y^3 > 0 and p*q*(p+q)^2*(p-q) > 0!
  have ha_pos : fzero ≺ a := flt_trans hc hca
  have hY_pos : fzero ≺ Y := fmul_pos hc hc
  have hX_gt_Y : Y ≺ X := flt_of_le_of_lt (fmul_le_mul_of_nonneg_right (fle_of_lt hca) (fle_of_lt hc))
                                          (fmul_lt_mul_of_pos_left hca ha_pos)
  have hu_gt_v : v ≺ u := fadd_lt_add hX_gt_Y hX_gt_Y
  have hv_pos : fzero ≺ v := fadd_pos hY_pos hY_pos
  have hu_pos : fzero ≺ u := flt_trans hv_pos hu_gt_v
  have hp_pos : fzero ≺ p := fadd_pos hu_pos hv_pos
  have hq_pos : fzero ≺ q := fsub_pos.mpr hu_gt_v
  have hpmq_pos : fzero ≺ p ⊟ q := by
    unfold p q fsub; rw [fneg_add, fneg_neg, fadd_assoc u, ← fadd_assoc v, fadd_comm v (fneg u),
        ← fadd_assoc u (fneg u ⊞ v) v, ← fadd_assoc u (fneg u) v, fadd_right_neg, fzero_add]
    exact fadd_pos hv_pos hv_pos
  have hpos_inner : fzero ≺ (p ⊠ q) ⊠ ((p ⊞ q) ⊠ (p ⊞ q)) ⊠ (p ⊟ q) :=
    fmul_pos (fmul_pos (fmul_pos hp_pos hq_pos) (fmul_pos (fadd_pos hp_pos hq_pos) (fadd_pos hp_pos hq_pos))) hpmq_pos
  have hfac_pos : fzero ≺ ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (Y ⊠ Y ⊠ Y) :=
    fmul_pos ffour_pos (fmul_pos (fmul_pos hY_pos hY_pos) hY_pos)
  rw [fmul_neg]
  have hlt := fadd_lt_add_left (fneg ((((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (Y ⊠ Y ⊠ Y)) ⊠
      ((p ⊠ q) ⊠ ((p ⊞ q) ⊠ (p ⊞ q)) ⊠ (p ⊟ q)))) (fmul_pos hfac_pos hpos_inner)
  rw [fadd_zero, fadd_left_neg] at hlt; exact hlt

/-! ### Counterexample Family 3: `2 × 2k` Torus (`Single A` on `{(0,0)} | {(1,0)}` when `λ₃ > λ₁` and `a, b > 0`) -/

theorem cov_2x2k_adj_row_A_neg {a b c d : F}
    (ha : fzero ≺ a) (hb : fzero ≺ b) (hc : fzero ≼ c) (hd : fzero ≼ d)
    (hlam : (a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ d ⊞ c ⊠ d) ≺ (a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ d ⊠ d)) :
    ∃ k : Nat, 0 < k ∧ ∃ C1 C2 : Vertex 2 (2 * k) → Bool,
      covSingle 2 (2 * k) a b c d .I C1 C2 ≺ fzero := by
  let u := a ⊠ a ⊞ b ⊠ b
  let v := c ⊠ d ⊞ c ⊠ d
  let x := a ⊠ b ⊞ a ⊠ b
  let y := c ⊠ c ⊞ d ⊠ d
  let L1 := u ⊞ v
  let r1 := u ⊟ v
  let L3 := x ⊞ y
  let r2 := x ⊟ y
  have hu_pos : fzero ≺ u := fadd_pos (fmul_pos ha ha) (fmul_pos hb hb)
  have hv_nn : fzero ≼ v := fadd_nonneg (fmul_nonneg hc hd) (fmul_nonneg hc hd)
  have hx_pos : fzero ≺ x := fadd_pos (fmul_pos ha hb) (fmul_pos ha hb)
  have hy_pos : fzero ≺ y := by
    -- If y = 0, then c = d = 0, so L3 = 2ab <= a^2 + b^2 = L1, contradicting hlam!
    cases flt_or_ge fzero y with
    | inl h => exact h
    | inr hle =>
      have hyz : y = fzero := fle_antisymm hle (fadd_nonneg (fsq_nonneg c) (fsq_nonneg d))
      have hc0 : c = fzero := by
        have h1 : c ⊠ c ≼ fzero := by
          have := fadd_le_add_left (c ⊠ c) (fsq_nonneg d); rw [fadd_zero] at this; exact hyz ▸ this
        have hc2 : c ⊠ c = fzero := fle_antisymm h1 (fsq_nonneg c)
        cases Classical.em (c = fzero) with
        | inl h => exact h
        | inr hnz => exact absurd hc2 (fmul_ne_zero hnz hnz)
      have hv0 : v = fzero := by unfold v; rw [hc0, fzero_mul, fzero_add]
      have hle_L : L3 ≼ L1 := by
        unfold L3 L1; rw [hyz, hv0, fadd_zero, fadd_zero]
        rw [← fsub_nonneg]
        have hsq : u ⊟ x = (a ⊟ b) ⊠ (a ⊟ b) := by
          unfold u x fsub; simp only [fleft_distrib, fright_distrib, fmul_neg, fneg_mul, fneg_neg, fneg_add]
          rw [fmul_comm b a]
          generalize a ⊠ a = A2; generalize b ⊠ b = B2; generalize fneg (a ⊠ b) = N
          rw [fadd_assoc A2 B2, fadd_comm B2 (N ⊞ N), ← fadd_assoc A2,
              ← fadd_assoc A2 N N, fadd_assoc (A2 ⊞ N) N B2]
        rw [hsq]; exact fsq_nonneg (a ⊟ b)
      exact absurd hle_L (flt_iff.mp hlam).2
  have hL1_pos : fzero ≺ L1 := fadd_pos_of_pos_of_nonneg hu_pos hv_nn
  have hL3_pos : fzero ≺ L3 := fadd_pos hx_pos hy_pos
  -- Key bounds: |r1| <= L1, |r2| < L3, and L1 < L3!
  have hr1_le : fabs r1 ≼ L1 := by
    rw [fabs_le_iff]; constructor
    · rw [← fsub_nonneg]; unfold r1 L1 fsub
      rw [fneg_neg, fadd_assoc u (fneg v) (u ⊞ v), fadd_comm (fneg v) (u ⊞ v),
          fadd_assoc u v (fneg v), fadd_right_neg, fadd_zero]
      exact fle_of_lt (fadd_pos hu_pos hu_pos)
    · rw [← fsub_nonneg]; unfold L1 r1 fsub
      rw [fneg_add, fneg_neg, fadd_assoc u v, ← fadd_assoc v (fneg u) v,
          fadd_comm v (fneg u), ← fadd_assoc u (fneg u ⊞ v) v, ← fadd_assoc u (fneg u) v,
          fadd_right_neg, fzero_add]
      exact fadd_nonneg hv_nn hv_nn
  have hr2_lt : fabs r2 ≺ L3 := by
    rw [fabs_lt_iff]; constructor
    · rw [← fsub_pos]; unfold r2 L3 fsub
      rw [fneg_neg, fadd_assoc x (fneg y) (x ⊞ y), fadd_comm (fneg y) (x ⊞ y),
          fadd_assoc x y (fneg y), fadd_right_neg, fadd_zero]
      exact fadd_pos hx_pos hx_pos
    · rw [← fsub_pos]; unfold L3 r2 fsub
      rw [fneg_add, fneg_neg, fadd_assoc x y, ← fadd_assoc y (fneg x) y,
          fadd_comm y (fneg x), ← fadd_assoc x (fneg x ⊞ y) y, ← fadd_assoc x (fneg x) y,
          fadd_right_neg, fzero_add]
      exact fadd_pos hy_pos hy_pos
  -- Choose K1 so (|r2|/L3)^m < 1/2 for all m >= K1,
  -- and K2 so (L1/L3)^m < b^2 / (32 * L3) for all m >= K2!
  have hhalf_pos : fzero ≺ finv (fone ⊞ fone : F) := finv_pos (ftwo_pos (F := F))
  obtain ⟨K1, hK1⟩ := fpow_ratio_ge (fabs_nonneg r2) hr2_lt hhalf_pos
  let c4 : F := (fone ⊞ fone) ⊠ (fone ⊞ fone)
  let c8 : F := c4 ⊠ (fone ⊞ fone)
  let c32 : F := c8 ⊠ c4
  have hc8_pos : fzero ≺ c8 := fmul_pos ffour_pos ftwo_pos
  have hc32_pos : fzero ≺ c32 := fmul_pos hc8_pos ffour_pos
  let eps : F := (b ⊠ b) ⊘ (c32 ⊠ L3)
  have heps_pos : fzero ≺ eps := fmul_pos (fmul_pos hb hb) (finv_pos (fmul_pos hc32_pos hL3_pos))
  obtain ⟨K2, hK2⟩ := fpow_ratio_ge (fle_of_lt hL1_pos) hlam heps_pos
  let k : Nat := K1 + K2 + 1
  have hk_pos : 0 < k := by omega
  let n : Nat := 2 * k
  have hn_pos : 0 < n := by omega
  let C1 : Vertex 2 n → Bool := fun s => s.1.val == 0 && s.2.val == 0
  let C2 : Vertex 2 n → Bool := fun s => s.1.val == 1 && s.2.val == 0
  refine ⟨k, hk_pos, C1, C2, ?_⟩
  rw [covSingle_eq_covPairSet]
  change covPairSet 2 n a b c d (fun p => p == .A) C1 C2 ≺ fzero
  unfold covPairSet
  let En  := fpow L1 n ⊞ fpow r1 n
  let Em  := fpow L1 (n - 1) ⊞ fpow r1 (n - 1)
  let On  := fpow L3 n ⊞ fpow r2 n
  let Om  := fpow L3 (n - 1) ⊞ fpow r2 (n - 1)
  have hfr := rowSym2_free a b c d
  have hla := rowSym2_leftA a b c d
  have hra := rowSym2_rightA a b c d
  have hba' := rowSym2_bothA a b c d
  have hv_eq : c ⊠ d ⊞ d ⊠ c = v := by unfold v; rw [fmul_comm d c]
  have hx_eq : a ⊠ b ⊞ b ⊠ a = x := by unfold x; rw [fmul_comm b a]
  have hZ : ZPart 2 n a b c d = En ⊞ On := by
    rw [ZPart_2_eq_ZRowSpecs, ZRowSpecs_eq_eigenvalues n hn_pos]
    simp only [hfr.1, hfr.2, hv_eq, hx_eq]
    rw [fprod_allFin_const n _ L1 (fun _ => rfl), fprod_allFin_const n _ r1 (fun _ => rfl),
        fprod_allFin_const n _ L3 (fun _ => rfl), fprod_allFin_const n _ r2 (fun _ => rfl)]
  have hZ1 : ZPairSet 2 n a b c d (fun p => p == .A) C1 = (a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om := by
    let sp1 : Fin n → RowSpec := fun i => if i.val = 0 then .leftIs (· == .A) else .free
    rw [ZPairSet_2_eq_ZRowSpecs n a b c d _ C1 sp1 (fun i => by
          by_cases h0 : i.val = 0
          · right; left; exact ⟨by simp [C1, h0], rfl, by dsimp only [sp1]; simp only [h0, ite_true]⟩
          · left; exact ⟨by simp [C1, h0], rfl, by dsimp only [sp1]; simp only [h0, ite_false]⟩),
        ZRowSpecs_eq_eigenvalues n hn_pos]
    rw [fprod_allFin_one hn_pos _ (a ⊠ a) L1 (by dsimp only [sp1]; simp only [ite_true, hla.1]; exact fadd_zero _)
          (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ a) r1 (by dsimp only [sp1]; simp only [ite_true, hla.1]; exact fsub_zero _)
          (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ b) L3 (by dsimp only [sp1]; simp only [ite_true, hla.2]; exact fadd_zero _)
          (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ b) r2 (by dsimp only [sp1]; simp only [ite_true, hla.2]; exact fsub_zero _)
          (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
        ← fleft_distrib, ← fleft_distrib]
  have hZ2 : ZPairSet 2 n a b c d (fun p => p == .A) C2 = (a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om := by
    let sp2 : Fin n → RowSpec := fun i => if i.val = 0 then .rightIs (· == .A) else .free
    rw [ZPairSet_2_eq_ZRowSpecs n a b c d _ C2 sp2 (fun i => by
          by_cases h0 : i.val = 0
          · right; right; left; exact ⟨rfl, by simp [C2, h0], by dsimp only [sp2]; simp only [h0, ite_true]⟩
          · left; exact ⟨rfl, by simp [C2, h0], by dsimp only [sp2]; simp only [h0, ite_false]⟩),
        ZRowSpecs_eq_eigenvalues n hn_pos]
    rw [fprod_allFin_one hn_pos _ (a ⊠ a) L1 (by dsimp only [sp2]; simp only [ite_true, hra.1]; exact fadd_zero _)
          (fun i hi => by dsimp only [sp2]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ a) r1 (by dsimp only [sp2]; simp only [ite_true, hra.1]; exact fsub_zero _)
          (fun i hi => by dsimp only [sp2]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ b) L3 (by dsimp only [sp2]; simp only [ite_true, hra.2, fadd_zero]; exact fmul_comm b a)
          (fun i hi => by dsimp only [sp2]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ b) r2 (by dsimp only [sp2]; simp only [ite_true, hra.2, fsub_zero]; exact fmul_comm b a)
          (fun i hi => by dsimp only [sp2]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
        ← fleft_distrib, ← fleft_distrib]
  have hZ12 : ZPairSet 2 n a b c d (fun p => p == .A) (unionSet C1 C2) = (a ⊠ a) ⊠ Em := by
    let sp12 : Fin n → RowSpec := fun i => if i.val = 0 then .bothIn (· == .A) else .free
    rw [ZPairSet_2_eq_ZRowSpecs n a b c d _ (unionSet C1 C2) sp12 (fun i => by
          by_cases h0 : i.val = 0
          · right; right; right; exact ⟨by simp [C1, C2, unionSet, h0], by simp [C1, C2, unionSet, h0], by dsimp only [sp12]; simp only [h0, ite_true]⟩
          · left; exact ⟨by simp [C1, C2, unionSet, h0], by simp [C1, C2, unionSet, h0], by dsimp only [sp12]; simp only [h0, ite_false]⟩),
        ZRowSpecs_eq_eigenvalues n hn_pos]
    rw [fprod_allFin_one hn_pos _ (a ⊠ a) L1 (by dsimp only [sp12]; simp only [ite_true, hba'.1]; exact fadd_zero _)
          (fun i hi => by dsimp only [sp12]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
        fprod_allFin_one hn_pos _ (a ⊠ a) r1 (by dsimp only [sp12]; simp only [ite_true, hba'.1]; exact fsub_zero _)
          (fun i hi => by dsimp only [sp12]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
        fprod_allFin_one hn_pos _ fzero L3 (by dsimp only [sp12]; simp only [ite_true, hba'.2]; exact fadd_zero _)
          (fun i hi => by dsimp only [sp12]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
        fprod_allFin_one hn_pos _ fzero r2 (by dsimp only [sp12]; simp only [ite_true, hba'.2]; exact fsub_zero _)
          (fun i hi => by dsimp only [sp12]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
        fzero_mul, fzero_mul, fadd_zero, fadd_zero, ← fleft_distrib]
  rw [hZ, hZ1, hZ2, hZ12]
  -- Bounds on En, Em, On, Om!
  have hEn_le : En ≼ (fone ⊞ fone) ⊠ fpow L1 n := by
    rw [fright_distrib, fone_mul]; exact fadd_le_add_left _ (fpow_abs_bound hr1_le n).2
  have hEm_nn : fzero ≼ Em := by
    have h1 := (fpow_abs_bound hr1_le (n - 1)).1
    have h2 := fadd_le_add_left (fpow L1 (n - 1)) h1
    rw [fadd_right_neg] at h2; exact h2
  have hEm_le : Em ≼ (fone ⊞ fone) ⊠ fpow L1 (n - 1) := by
    rw [fright_distrib, fone_mul]; exact fadd_le_add_left _ (fpow_abs_bound hr1_le (n - 1)).2
  have hOn_le : On ≼ (fone ⊞ fone) ⊠ fpow L3 n := by
    rw [fright_distrib, fone_mul]; exact fadd_le_add_left _ (fpow_abs_bound (fle_of_lt hr2_lt) n).2
  have hm_ge1 : K1 ≤ n - 1 := by omega
  have hm_ge2 : K2 ≤ n - 1 := by omega
  have hOm_ge : finv (fone ⊞ fone) ⊠ fpow L3 (n - 1) ≼ Om := by
    have hlt := hK1 (n - 1) hm_ge1
    have hlo := (fpow_abs_bound (fle_refl (fabs r2)) (n - 1)).1
    have hneg_lt : fneg (finv (fone ⊞ fone) ⊠ fpow L3 (n - 1)) ≼ fpow r2 (n - 1) :=
      fle_trans (fneg_le_neg (fle_of_lt hlt)) hlo
    have hadd := fadd_le_add_left (fpow L3 (n - 1)) hneg_lt
    have h1mhalf : fpow L3 (n - 1) ⊞ fneg (finv (fone ⊞ fone) ⊠ fpow L3 (n - 1)) =
        finv (fone ⊞ fone) ⊠ fpow L3 (n - 1) := by
      have h2half : finv (fone ⊞ fone : F) ⊞ finv (fone ⊞ fone) = fone := by
        rw [← fone_mul (finv (fone ⊞ fone)), ← fright_distrib, fmul_inv_cancel (Ne.symm (fne_of_lt (ftwo_pos (F := F))))]
      conv => lhs; arg 1; rw [← fone_mul (fpow L3 (n - 1)), ← h2half, fright_distrib]
      rw [fadd_assoc, fadd_right_neg, fadd_zero]
    rw [h1mhalf] at hadd; exact hadd
  have hOm_nn : fzero ≼ Om := fle_trans (fmul_nonneg (fle_of_lt hhalf_pos) (fpow_nonneg (fle_of_lt hL3_pos) _)) hOm_ge
  -- Upper bound LHS = (En + On) * (a^2 * Em) <= 8 * a^2 * L1^(n-1) * L3^n!
  have hEn_le_On_ub : En ⊞ On ≼ ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ fpow L3 n := by
    have hL1n_le : fpow L1 n ≼ fpow L3 n := fpow_le_pow (fle_of_lt hL1_pos) (fle_of_lt hlam) n
    have h1 : En ≼ (fone ⊞ fone) ⊠ fpow L3 n := fle_trans hEn_le (fmul_le_mul_of_nonneg_left hL1n_le (fle_of_lt ftwo_pos))
    have h2 := fadd_le_add h1 hOn_le
    rw [← fright_distrib] at h2
    have h22 : (fone ⊞ fone : F) ⊞ (fone ⊞ fone) = (fone ⊞ fone) ⊠ (fone ⊞ fone) := by rw [fleft_distrib, fmul_one]
    rw [h22] at h2; exact h2
  have hLHS_le : (En ⊞ On) ⊠ ((a ⊠ a) ⊠ Em) ≼
      (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (fone ⊞ fone)) ⊠ (a ⊠ a) ⊠ fpow L1 (n - 1) ⊠ fpow L3 n := by
    have ha2_nn : fzero ≼ a ⊠ a := fsq_nonneg a
    have h1 := fmul_le_mul_of_nonneg_right hEn_le_On_ub (fmul_nonneg ha2_nn hEm_nn)
    have h2 := fmul_le_mul_of_nonneg_left (fmul_le_mul_of_nonneg_left hEm_le ha2_nn)
                 (fmul_nonneg (fle_of_lt ffour_pos) (fpow_nonneg (fle_of_lt hL3_pos) n))
    have h3 := fle_trans h1 h2
    have hrearr :
        (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ fpow L3 n) ⊠ ((a ⊠ a) ⊠ ((fone ⊞ fone) ⊠ fpow L1 (n - 1))) =
        (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (fone ⊞ fone)) ⊠ (a ⊠ a) ⊠ fpow L1 (n - 1) ⊠ fpow L3 n := by
      generalize ((fone ⊞ fone : F) ⊠ (fone ⊞ fone)) = c4; generalize (fone ⊞ fone : F) = c2
      generalize fpow L3 n = P3; generalize fpow L1 (n - 1) = P1; generalize (a ⊠ a) = A2
      rw [fmul_comm A2 (c2 ⊠ P1), fmul_assoc c2 P1 A2, fmul_comm P1 A2, ← fmul_assoc c2 A2 P1,
          ← fmul_assoc (c4 ⊠ P3) (c2 ⊠ A2) P1, fmul_assoc c4 P3 (c2 ⊠ A2),
          fmul_comm P3 (c2 ⊠ A2), ← fmul_assoc c4 (c2 ⊠ A2) P3, ← fmul_assoc c4 c2 A2,
          fmul_assoc (c4 ⊠ c2 ⊠ A2) P3 P1, fmul_comm P3 P1, ← fmul_assoc]
    rw [hrearr] at h3; exact h3
  -- Lower bound RHS = ((a^2 Em + ab Om)^2) >= (ab Om)^2 >= (1/4) * a^2 b^2 * L3^(2n-2)!
  have hRHS_ge : (finv ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (a ⊠ a)) ⊠ (b ⊠ b) ⊠
      (fpow L3 (n - 1) ⊠ fpow L3 (n - 1)) ≼
      ((a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om) ⊠ ((a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om) := by
    have h1 : (a ⊠ b) ⊠ Om ≼ (a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om := by
      have := fadd_le_add_right ((a ⊠ b) ⊠ Om) (fmul_nonneg (fsq_nonneg a) hEm_nn)
      rw [fzero_add] at this; exact this
    have hab_nn : fzero ≼ a ⊠ b := fmul_nonneg (fle_of_lt ha) (fle_of_lt hb)
    have h2 : (a ⊠ b) ⊠ (finv (fone ⊞ fone) ⊠ fpow L3 (n - 1)) ≼ (a ⊠ b) ⊠ Om :=
      fmul_le_mul_of_nonneg_left hOm_ge hab_nn
    have h3 := fle_trans h2 h1
    have hlo_nn : fzero ≼ (a ⊠ b) ⊠ (finv (fone ⊞ fone) ⊠ fpow L3 (n - 1)) :=
      fmul_nonneg hab_nn (fmul_nonneg (fle_of_lt hhalf_pos) (fpow_nonneg (fle_of_lt hL3_pos) _))
    have hsq := fle_trans (fmul_le_mul_of_nonneg_right h3 hlo_nn)
                          (fmul_le_mul_of_nonneg_left h3 (fle_trans hlo_nn h3))
    have hinv4 : (finv (fone ⊞ fone) : F) ⊠ finv (fone ⊞ fone) = finv ((fone ⊞ fone) ⊠ (fone ⊞ fone)) := by
      have hnz4 : ((fone ⊞ fone : F) ⊠ (fone ⊞ fone)) ≠ fzero := Ne.symm (fne_of_lt ffour_pos)
      have hnz2 : (fone ⊞ fone : F) ≠ fzero := Ne.symm (fne_of_lt ftwo_pos)
      have h1 : (((fone ⊞ fone : F) ⊠ (fone ⊞ fone)) ⊠ (finv (fone ⊞ fone) ⊠ finv (fone ⊞ fone))) = fone := by
        rw [fmul_assoc (fone ⊞ fone), ← fmul_assoc (fone ⊞ fone) (finv (fone ⊞ fone)),
            fmul_inv_cancel hnz2, fone_mul, fmul_inv_cancel hnz2]
      have h2 := congrArg (fun z => finv ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ z) h1
      rw [← fmul_assoc, fmul_comm (finv _) ((fone ⊞ fone) ⊠ (fone ⊞ fone)),
          fmul_inv_cancel hnz4, fone_mul, fmul_one] at h2
      exact h2
    have hrearr :
        ((a ⊠ b) ⊠ (finv (fone ⊞ fone) ⊠ fpow L3 (n - 1))) ⊠
        ((a ⊠ b) ⊠ (finv (fone ⊞ fone) ⊠ fpow L3 (n - 1))) =
        (finv ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (a ⊠ a)) ⊠ (b ⊠ b) ⊠
        (fpow L3 (n - 1) ⊠ fpow L3 (n - 1)) := by
      rw [← hinv4]
      generalize (finv (fone ⊞ fone) : F) = H; generalize fpow L3 (n - 1) = P
      have hab2 : (a ⊠ b) ⊠ (a ⊠ b) = (a ⊠ a) ⊠ (b ⊠ b) := by
        rw [fmul_assoc, ← fmul_assoc b a b, fmul_comm b a, fmul_assoc, ← fmul_assoc]
      have hHP2 : (H ⊠ P) ⊠ (H ⊠ P) = (H ⊠ H) ⊠ (P ⊠ P) := by
        rw [fmul_assoc, ← fmul_assoc P H P, fmul_comm P H, fmul_assoc, ← fmul_assoc]
      rw [fmul_assoc (a ⊠ b) (H ⊠ P), ← fmul_assoc (H ⊠ P) (a ⊠ b), fmul_comm (H ⊠ P) (a ⊠ b),
          fmul_assoc (a ⊠ b) (H ⊠ P), ← fmul_assoc (a ⊠ b) (a ⊠ b), hab2, hHP2,
          fmul_comm ((a ⊠ a) ⊠ (b ⊠ b)) ((H ⊠ H) ⊠ (P ⊠ P)),
          fmul_assoc (H ⊠ H) (P ⊠ P), fmul_comm (P ⊠ P) ((a ⊠ a) ⊠ (b ⊠ b)),
          ← fmul_assoc (H ⊠ H), ← fmul_assoc (H ⊠ H)]
    rw [hrearr] at hsq; exact hsq
  -- Now compare the upper bound of LHS with the lower bound of RHS using hK2!
  have hstrict :
      (((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (fone ⊞ fone)) ⊠ (a ⊠ a) ⊠ fpow L1 (n - 1) ⊠ fpow L3 n ≺
      (finv ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (a ⊠ a)) ⊠ (b ⊠ b) ⊠
      (fpow L3 (n - 1) ⊠ fpow L3 (n - 1)) := by
    have hlt2 := hK2 (n - 1) hm_ge2
    have hcoeff_pos : fzero ≺ c8 ⊠ (a ⊠ a) ⊠ fpow L3 n :=
      fmul_pos (fmul_pos hc8_pos (fmul_pos ha ha)) (fpow_pos hL3_pos n)
    have hmul := fmul_lt_mul_of_pos_left hlt2 hcoeff_pos
    have hL3n : fpow L3 n = fpow L3 (n - 1) ⊠ L3 := by
      have hn1 : n = (n - 1) + 1 := by omega
      conv => lhs; rw [hn1, fpow]
    have hcancel : (c8 ⊠ L3) ⊠ finv (c32 ⊠ L3) = finv c4 := by
      have hnz4 : c4 ≠ fzero := Ne.symm (fne_of_lt ffour_pos)
      have hnz32L : c32 ⊠ L3 ≠ fzero := Ne.symm (fne_of_lt (fmul_pos hc32_pos hL3_pos))
      have h1 : (c32 ⊠ L3) ⊠ finv c4 = c8 ⊠ L3 := by
        unfold c32
        rw [fmul_assoc (c8 ⊠ c4), fmul_comm L3 (finv c4), ← fmul_assoc (c8 ⊠ c4),
            fmul_assoc c8 c4 (finv c4), fmul_inv_cancel hnz4, fmul_one]
      have h2 := congrArg (fun z => z ⊠ finv (c32 ⊠ L3)) h1
      rw [fmul_assoc (c32 ⊠ L3), fmul_comm (finv c4) (finv (c32 ⊠ L3)),
          ← fmul_assoc (c32 ⊠ L3), fmul_inv_cancel hnz32L, fone_mul] at h2
      exact h2.symm
    have hlhs_eq : (c8 ⊠ (a ⊠ a) ⊠ fpow L3 n) ⊠ fpow L1 (n - 1) =
        c8 ⊠ (a ⊠ a) ⊠ fpow L1 (n - 1) ⊠ fpow L3 n := by
      rw [fmul_assoc (c8 ⊠ (a ⊠ a)), fmul_comm (fpow L3 n) (fpow L1 (n - 1)), ← fmul_assoc]
    have hrhs_eq : (c8 ⊠ (a ⊠ a) ⊠ fpow L3 n) ⊠ (eps ⊠ fpow L3 (n - 1)) =
        (finv c4 ⊠ (a ⊠ a)) ⊠ (b ⊠ b) ⊠ (fpow L3 (n - 1) ⊠ fpow L3 (n - 1)) := by
      rw [hL3n]; unfold eps fdiv
      generalize fpow L3 (n - 1) = P; generalize (a ⊠ a) = A2; generalize (b ⊠ b) = B2
      let Inv := finv (c32 ⊠ L3)
      change (c8 ⊠ A2 ⊠ (P ⊠ L3)) ⊠ ((B2 ⊠ Inv) ⊠ P) = _
      rw [fmul_assoc c8 A2 (P ⊠ L3), fmul_comm A2 (P ⊠ L3), ← fmul_assoc c8 (P ⊠ L3) A2,
          fmul_comm P L3, ← fmul_assoc c8 L3 P,
          fmul_assoc (c8 ⊠ L3) P A2,
          fmul_assoc (c8 ⊠ L3) (P ⊠ A2) ((B2 ⊠ Inv) ⊠ P),
          fmul_comm (P ⊠ A2) ((B2 ⊠ Inv) ⊠ P),
          ← fmul_assoc (c8 ⊠ L3) ((B2 ⊠ Inv) ⊠ P) (P ⊠ A2),
          ← fmul_assoc (c8 ⊠ L3) (B2 ⊠ Inv) P,
          fmul_comm B2 Inv, ← fmul_assoc (c8 ⊠ L3) Inv B2, hcancel,
          fmul_assoc (finv c4) B2 P,
          fmul_assoc (finv c4) (B2 ⊠ P) (P ⊠ A2),
          fmul_comm (B2 ⊠ P) (P ⊠ A2),
          fmul_comm P A2,
          fmul_assoc A2 P (B2 ⊠ P), ← fmul_assoc P B2 P, fmul_comm P B2, fmul_assoc B2 P P,
          ← fmul_assoc A2 B2 (P ⊠ P), ← fmul_assoc (finv c4) (A2 ⊠ B2) (P ⊠ P),
          ← fmul_assoc (finv c4) A2 B2]
    rw [hlhs_eq, hrhs_eq] at hmul; exact hmul
  have hlt_all := flt_of_le_of_lt hLHS_le (flt_of_lt_of_le hstrict hRHS_ge)
  have hsub := fadd_lt_add_right (fneg (((a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om) ⊠ ((a ⊠ a) ⊠ Em ⊞ (a ⊠ b) ⊠ Om))) hlt_all
  rw [fadd_right_neg] at hsub; exact hsub


/-! ### Counterexample Family 4: `2 × 2k` Torus (`Single B` on `{(0,0)} | {(0,1),(1,1)}` when `λ₁ = λ₃`, `a > b > 0`, `c > d ≥ 0`) -/

theorem cov_2x2k_1v2row_B_neg {a b c d : F}
    (hb : fzero ≺ b) (hba : b ≺ a) (hd : fzero ≼ d) (hdc : d ≺ c)
    (hdiff : a ⊟ b = c ⊟ d) :
    ∃ k : Nat, 0 < k ∧ ∃ C1 C2 : Vertex 2 (2 * k) → Bool,
      covSingle 2 (2 * k) a b c d .III C1 C2 ≺ fzero := by
  let u := a ⊠ a ⊞ b ⊠ b
  let v := c ⊠ d ⊞ c ⊠ d
  let x := a ⊠ b ⊞ a ⊠ b
  let y := c ⊠ c ⊞ d ⊠ d
  let L := u ⊞ v
  let r1 := u ⊟ v
  let r2 := x ⊟ y
  have ha : fzero ≺ a := flt_trans hb hba
  have hc : fzero ≺ c := flt_of_le_of_lt hd hdc
  have hu_pos : fzero ≺ u := fadd_pos (fmul_pos ha ha) (fmul_pos hb hb)
  have hv_nn : fzero ≼ v := fadd_nonneg (fmul_nonneg (fle_of_lt hc) hd) (fmul_nonneg (fle_of_lt hc) hd)
  have hx_pos : fzero ≺ x := fadd_pos (fmul_pos ha hb) (fmul_pos ha hb)
  have hy_pos : fzero ≺ y := fadd_pos_of_pos_of_nonneg (fmul_pos hc hc) (fsq_nonneg d)
  have hL_pos : fzero ≺ L := fadd_pos_of_pos_of_nonneg hu_pos hv_nn
  -- First prove L = x + y (from a - b = c - d)!
  have hL_eq : x ⊞ y = L := by
    have hsq_id : ∀ p q : F, (p ⊠ p ⊞ q ⊠ q) ⊟ (p ⊠ q ⊞ p ⊠ q) = (p ⊟ q) ⊠ (p ⊟ q) := by
      intro p q
      unfold fsub; simp only [fleft_distrib, fright_distrib, fmul_neg, fneg_mul, fneg_neg, fneg_add]
      rw [fmul_comm q p]
      generalize p ⊠ p = P2; generalize q ⊠ q = Q2; generalize fneg (p ⊠ q) = N
      rw [fadd_assoc P2 Q2, fadd_comm Q2 (N ⊞ N), ← fadd_assoc P2,
          ← fadd_assoc P2 N N, fadd_assoc (P2 ⊞ N) N Q2]
    have h1 : u ⊟ x = y ⊟ v := by
      unfold u x y v; rw [hsq_id a b, hsq_id c d, hdiff]
    have h2 := congrArg (fun z => z ⊞ (x ⊞ v)) h1
    have hl : (u ⊟ x) ⊞ (x ⊞ v) = L := by
      unfold L fsub
      rw [fadd_assoc u (fneg x) (x ⊞ v), ← fadd_assoc (fneg x) x v, fadd_left_neg, fzero_add]
    have hr : (y ⊟ v) ⊞ (x ⊞ v) = x ⊞ y := by
      unfold fsub
      rw [fadd_comm x v, fadd_assoc y (fneg v) (v ⊞ x), ← fadd_assoc (fneg v) v x,
          fadd_left_neg, fzero_add, fadd_comm]
    rw [hl, hr] at h2; exact h2.symm
  -- Bound |r2| < L (always true since x > 0 and y > 0)!
  have hr2_lt : fabs r2 ≺ L := by
    rw [← hL_eq, fabs_lt_iff]; constructor
    · rw [← fsub_pos]; unfold r2 fsub
      rw [fneg_neg, fadd_assoc x (fneg y) (x ⊞ y), fadd_comm (fneg y) (x ⊞ y),
          fadd_assoc x y (fneg y), fadd_right_neg, fadd_zero]
      exact fadd_pos hx_pos hx_pos
    · rw [← fsub_pos]; unfold r2 fsub
      rw [fneg_add, fneg_neg, fadd_assoc x y, ← fadd_assoc y (fneg x) y,
          fadd_comm y (fneg x), ← fadd_assoc x (fneg x ⊞ y) y, ← fadd_assoc x (fneg x) y,
          fadd_right_neg, fzero_add]
      exact fadd_pos hy_pos hy_pos
  -- Common formula for cov on T_{2, 2k} for any k >= 1 (so n = 2*k >= 2)!
  have hcov_formula : ∀ k : Nat, 0 < k →
      let n := 2 * k
      let C1 : Vertex 2 n → Bool := fun s => s.1.val == 0 && s.2.val == 0
      let C2 : Vertex 2 n → Bool := fun s => s.2.val == 1
      let E : Nat → F := fun m => fpow L m ⊞ fpow r1 m
      let O : Nat → F := fun m => fpow L m ⊞ fpow r2 m
      covSingle 2 n a b c d .III C1 C2 =
        (E n ⊞ O n) ⊠ ((b ⊠ b) ⊠ (b ⊠ b) ⊠ E (n - 2)) ⊟
        ((b ⊠ b) ⊠ E (n - 1) ⊞ (a ⊠ b) ⊠ O (n - 1)) ⊠ ((b ⊠ b) ⊠ E (n - 1)) := by
    intro k hk n C1 C2 E O
    have hn_pos : 0 < n := by omega
    have hn_ge2 : 2 ≤ n := by omega
    rw [covSingle_eq_covPairSet]
    change covPairSet 2 n a b c d (fun p => p == .B) C1 C2 = _
    unfold covPairSet
    have hfr := rowSym2_free a b c d
    have hlb := rowSym2_leftB a b c d
    have hbb := rowSym2_bothB a b c d
    have hv_eq : c ⊠ d ⊞ d ⊠ c = v := by unfold v; rw [fmul_comm d c]
    have hx_eq : a ⊠ b ⊞ b ⊠ a = x := by unfold x; rw [fmul_comm b a]
    have hZ : ZPart 2 n a b c d = E n ⊞ O n := by
      rw [ZPart_2_eq_ZRowSpecs, ZRowSpecs_eq_eigenvalues n hn_pos]
      simp only [hfr.1, hfr.2, hv_eq, hx_eq]
      rw [fprod_allFin_const n _ L (fun _ => rfl), fprod_allFin_const n _ r1 (fun _ => rfl),
          fprod_allFin_const n _ L (fun _ => hL_eq), fprod_allFin_const n _ r2 (fun _ => rfl)]
    have hZ1 : ZPairSet 2 n a b c d (fun p => p == .B) C1 = (b ⊠ b) ⊠ E (n - 1) ⊞ (a ⊠ b) ⊠ O (n - 1) := by
      let sp1 : Fin n → RowSpec := fun i => if i.val = 0 then .leftIs (· == .B) else .free
      rw [ZPairSet_2_eq_ZRowSpecs n a b c d _ C1 sp1 (fun i => by
            by_cases h0 : i.val = 0
            · right; left; exact ⟨by simp [C1, h0], by simp [C1], by simp [sp1, h0]⟩
            · left; exact ⟨by simp [C1, h0], by simp [C1], by simp [sp1, h0]⟩),
          ZRowSpecs_eq_eigenvalues n hn_pos]
      rw [fprod_allFin_one hn_pos _ (b ⊠ b) L (by dsimp only [sp1]; simp only [ite_true, hlb.1]; exact fadd_zero _)
            (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
          fprod_allFin_one hn_pos _ (b ⊠ b) r1 (by dsimp only [sp1]; simp only [ite_true, hlb.1]; exact fsub_zero _)
            (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.1, hv_eq]; rfl),
          fprod_allFin_one hn_pos _ (a ⊠ b) L (by dsimp only [sp1]; simp only [ite_true, hlb.2, fadd_zero]; exact fmul_comm b a)
            (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.2, hx_eq]; exact hL_eq),
          fprod_allFin_one hn_pos _ (a ⊠ b) r2 (by dsimp only [sp1]; simp only [ite_true, hlb.2, fsub_zero]; exact fmul_comm b a)
            (fun i hi => by dsimp only [sp1]; simp only [hi, ite_false, hfr.2, hx_eq]; rfl),
          ← fleft_distrib, ← fleft_distrib]
    have hZ2 : ZPairSet 2 n a b c d (fun p => p == .B) C2 = (b ⊠ b) ⊠ E (n - 1) := by
      let sp2 : Fin n → RowSpec := fun i => if i.val = 1 then .bothIn (· == .B) else .free
      rw [ZPairSet_2_eq_ZRowSpecs n a b c d _ C2 sp2 (fun i => by
            by_cases h1 : i.val = 1
            · right; right; right; exact ⟨by simp [C2, h1], by simp [C2, h1], by simp [sp2, h1]⟩
            · left; exact ⟨by simp [C2, h1], by simp [C2, h1], by simp [sp2, h1]⟩),
          ZRowSpecs_eq_eigenvalues n hn_pos]
      have hpow_n1 : L ⊠ (b ⊠ b) ⊠ fpow L (n - 2) = (b ⊠ b) ⊠ fpow L (n - 1) := by
        have hm1 : n - 1 = (n - 2) + 1 := by omega
        rw [hm1, fpow, fmul_comm L (b ⊠ b), fmul_assoc (b ⊠ b) L (fpow L (n - 2)), fmul_comm L (fpow L (n - 2))]
      have hpow_r1 : r1 ⊠ (b ⊠ b) ⊠ fpow r1 (n - 2) = (b ⊠ b) ⊠ fpow r1 (n - 1) := by
        have hm1 : n - 1 = (n - 2) + 1 := by omega
        rw [hm1, fpow, fmul_comm r1 (b ⊠ b), fmul_assoc (b ⊠ b) r1 (fpow r1 (n - 2)), fmul_comm r1 (fpow r1 (n - 2))]
      rw [fprod_allFin_two hn_ge2 _ L (b ⊠ b) L (by dsimp only [sp2]; simp only [Nat.reduceEqDiff, ite_false, hfr.1, hv_eq]; rfl)
            (by dsimp only [sp2]; simp only [ite_true, hbb.1]; exact fadd_zero _)
            (fun i _ h1 => by dsimp only [sp2]; simp only [h1, ite_false, hfr.1, hv_eq]; rfl),
          fprod_allFin_two hn_ge2 _ r1 (b ⊠ b) r1 (by dsimp only [sp2]; simp only [Nat.reduceEqDiff, ite_false, hfr.1, hv_eq]; rfl)
            (by dsimp only [sp2]; simp only [ite_true, hbb.1]; exact fsub_zero _)
            (fun i _ h1 => by dsimp only [sp2]; simp only [h1, ite_false, hfr.1, hv_eq]; rfl),
          fprod_allFin_two hn_ge2 _ L fzero L (by dsimp only [sp2]; simp only [Nat.reduceEqDiff, ite_false, hfr.2, hx_eq]; exact hL_eq)
            (by dsimp only [sp2]; simp only [ite_true, hbb.2]; exact fadd_zero _)
            (fun i _ h1 => by dsimp only [sp2]; simp only [h1, ite_false, hfr.2, hx_eq]; exact hL_eq),
          fprod_allFin_two hn_ge2 _ r2 fzero r2 (by dsimp only [sp2]; simp only [Nat.reduceEqDiff, ite_false, hfr.2, hx_eq]; rfl)
            (by dsimp only [sp2]; simp only [ite_true, hbb.2]; exact fsub_zero _)
            (fun i _ h1 => by dsimp only [sp2]; simp only [h1, ite_false, hfr.2, hx_eq]; rfl),
          fmul_zero, fmul_zero, fzero_mul, fzero_mul, fadd_zero, fadd_zero,
          hpow_n1, hpow_r1, ← fleft_distrib]
    have hZ12 : ZPairSet 2 n a b c d (fun p => p == .B) (unionSet C1 C2) = (b ⊠ b) ⊠ (b ⊠ b) ⊠ E (n - 2) := by
      let sp12 : Fin n → RowSpec := fun i =>
        if i.val = 0 then .leftIs (· == .B) else if i.val = 1 then .bothIn (· == .B) else .free
      rw [ZPairSet_2_eq_ZRowSpecs n a b c d _ (unionSet C1 C2) sp12 (fun i => by
            by_cases h0 : i.val = 0
            · right; left; exact ⟨by simp [C1, C2, unionSet, h0], by simp [C1, C2, unionSet, h0], by simp [sp12, h0]⟩
            · by_cases h1 : i.val = 1
              · right; right; right; exact ⟨by simp [C1, C2, unionSet, h1], by simp [C1, C2, unionSet, h1], by simp [sp12, h1]⟩
              · left; exact ⟨by simp [C1, C2, unionSet, h0, h1], by simp [C1, C2, unionSet, h1], by simp [sp12, h0, h1]⟩),
          ZRowSpecs_eq_eigenvalues n hn_pos]
      rw [fprod_allFin_two hn_ge2 _ (b ⊠ b) (b ⊠ b) L (by dsimp only [sp12]; simp only [ite_true, hlb.1]; exact fadd_zero _)
            (by dsimp only [sp12]; simp only [Nat.reduceEqDiff, ite_false, ite_true, hbb.1]; exact fadd_zero _)
            (fun i h0 h1 => by dsimp only [sp12]; simp only [h0, h1, ite_false, hfr.1, hv_eq]; rfl),
          fprod_allFin_two hn_ge2 _ (b ⊠ b) (b ⊠ b) r1 (by dsimp only [sp12]; simp only [ite_true, hlb.1]; exact fsub_zero _)
            (by dsimp only [sp12]; simp only [Nat.reduceEqDiff, ite_false, ite_true, hbb.1]; exact fsub_zero _)
            (fun i h0 h1 => by dsimp only [sp12]; simp only [h0, h1, ite_false, hfr.1, hv_eq]; rfl),
          fprod_allFin_two hn_ge2 _ (a ⊠ b) fzero L (by dsimp only [sp12]; simp only [ite_true, hlb.2, fadd_zero]; exact fmul_comm b a)
            (by dsimp only [sp12]; simp only [Nat.reduceEqDiff, ite_false, ite_true, hbb.2]; exact fadd_zero _)
            (fun i h0 h1 => by dsimp only [sp12]; simp only [h0, h1, ite_false, hfr.2, hx_eq]; exact hL_eq),
          fprod_allFin_two hn_ge2 _ (a ⊠ b) fzero r2 (by dsimp only [sp12]; simp only [ite_true, hlb.2, fsub_zero]; exact fmul_comm b a)
            (by dsimp only [sp12]; simp only [Nat.reduceEqDiff, ite_false, ite_true, hbb.2]; exact fsub_zero _)
            (fun i h0 h1 => by dsimp only [sp12]; simp only [h0, h1, ite_false, hfr.2, hx_eq]; rfl),
          fmul_zero, fzero_mul, fzero_mul, fadd_zero, fadd_zero, ← fleft_distrib]
    rw [hZ, hZ1, hZ2, hZ12]
  -- Helper: L^n * L^(n-2) = L^(n-1) * L^(n-1) for n >= 2
  have hLpow_bal : ∀ n : Nat, 2 ≤ n → fpow L n ⊠ fpow L (n - 2) = fpow L (n - 1) ⊠ fpow L (n - 1) := by
    intro n hn
    have h1 : n = (n - 1) + 1 := by omega
    have h2 : n - 1 = (n - 2) + 1 := by omega
    conv => lhs; arg 1; rw [h1, fpow]
    conv => rhs; arg 2; rw [h2, fpow]
    rw [fmul_assoc (fpow L (n - 1)) L (fpow L (n - 2)), fmul_comm L (fpow L (n - 2))]
  -- Split on d = 0 vs d > 0!
  cases Classical.em (d = fzero) with
  | inl hd0 =>
    -- Case d = 0: v = 0, r1 = L, E m = 2 * L^m!
    have hv0 : v = fzero := by unfold v; rw [hd0, fmul_zero, fadd_zero]
    have hr1_eq : r1 = L := by unfold r1 L; rw [hv0, fadd_zero, fsub_zero]
    have hab_pos : fzero ≺ a ⊞ b := fadd_pos ha hb
    have hamb_pos : fzero ≺ a ⊟ b := fsub_pos.mpr hba
    let eps : F := (a ⊟ b) ⊘ ((fone ⊞ fone) ⊠ (a ⊞ b))
    have heps_pos : fzero ≺ eps := fmul_pos hamb_pos (finv_pos (fmul_pos ftwo_pos hab_pos))
    obtain ⟨K, hK⟩ := fpow_ratio_ge (fabs_nonneg r2) hr2_lt heps_pos
    let k : Nat := K + 1
    have hk_pos : 0 < k := by omega
    let n : Nat := 2 * k
    have hn_ge2 : 2 ≤ n := by omega
    let C1 : Vertex 2 n → Bool := fun s => s.1.val == 0 && s.2.val == 0
    let C2 : Vertex 2 n → Bool := fun s => s.2.val == 1
    refine ⟨k, hk_pos, C1, C2, ?_⟩
    rw [hcov_formula k hk_pos]
    -- E m = 2 * L^m
    have hE_eq : ∀ m, fpow L m ⊞ fpow r1 m = (fone ⊞ fone) ⊠ fpow L m := fun m => by
      rw [hr1_eq, fright_distrib, fone_mul]
    -- O n <= (1 + eps) L^n and O (n-1) >= (1 - eps) L^(n-1)
    have hOn_ub : fpow L n ⊞ fpow r2 n ≼ (fone ⊞ eps) ⊠ fpow L n := by
      have h1 := fle_trans (fpow_abs_bound (fle_refl (fabs r2)) n).2 (fle_of_lt (hK n (by omega)))
      have h2 := fadd_le_add_left (fpow L n) h1
      rw [fright_distrib, fone_mul]; exact h2
    have hOm_lb : (fone ⊟ eps) ⊠ fpow L (n - 1) ≼ fpow L (n - 1) ⊞ fpow r2 (n - 1) := by
      have h1 := fle_trans (fneg_le_neg (fle_of_lt (hK (n - 1) (by omega)))) (fpow_abs_bound (fle_refl (fabs r2)) (n - 1)).1
      have h2 := fadd_le_add_left (fpow L (n - 1)) h1
      rw [fsub_mul, fone_mul]; exact h2
    -- LHS <= (3 + eps) * 2 * b^4 * L^(2n-2), RHS >= (2b + a(1-eps)) * 2 * b^3 * L^(2n-2)
    have hL2_pos : fzero ≺ fpow L (n - 1) ⊠ fpow L (n - 1) := fmul_pos (fpow_pos hL_pos _) (fpow_pos hL_pos _)
    have h2b3_pos : fzero ≺ (fone ⊞ fone) ⊠ ((b ⊠ b) ⊠ b) := fmul_pos ftwo_pos (fmul_pos (fmul_pos hb hb) hb)
    have hcoeff_lt : b ⊠ ((fone ⊞ fone) ⊞ (fone ⊞ eps)) ≺ (fone ⊞ fone) ⊠ b ⊞ a ⊠ (fone ⊟ eps) := by
      -- Equivalently (a + b) * eps < a - b!
      have hstep : (a ⊞ b) ⊠ eps ≺ a ⊟ b := by
        unfold eps fdiv
        have hnz : (fone ⊞ fone) ⊠ (a ⊞ b) ≠ fzero := Ne.symm (fne_of_lt (fmul_pos ftwo_pos hab_pos))
        have hnz2 : (fone ⊞ fone : F) ≠ fzero := Ne.symm (fne_of_lt ftwo_pos)
        have hhalf_eq : (a ⊞ b) ⊠ ((a ⊟ b) ⊠ finv ((fone ⊞ fone) ⊠ (a ⊞ b))) = finv (fone ⊞ fone) ⊠ (a ⊟ b) := by
          have h1 : ((fone ⊞ fone) ⊠ (a ⊞ b)) ⊠ (finv (fone ⊞ fone) ⊠ (a ⊟ b)) = (a ⊞ b) ⊠ (a ⊟ b) := by
            rw [fmul_assoc (fone ⊞ fone), ← fmul_assoc (a ⊞ b) (finv (fone ⊞ fone)),
                fmul_comm (a ⊞ b) (finv (fone ⊞ fone)),
                fmul_assoc (finv (fone ⊞ fone)) (a ⊞ b) (a ⊟ b),
                ← fmul_assoc (fone ⊞ fone) (finv (fone ⊞ fone)),
                fmul_inv_cancel hnz2, fone_mul]
          have h2 := congrArg (fun z => z ⊠ finv ((fone ⊞ fone) ⊠ (a ⊞ b))) h1
          rw [fmul_assoc ((fone ⊞ fone) ⊠ (a ⊞ b)), fmul_comm (finv (fone ⊞ fone) ⊠ (a ⊟ b)),
              ← fmul_assoc ((fone ⊞ fone) ⊠ (a ⊞ b)), fmul_inv_cancel hnz, fone_mul] at h2
          rw [← fmul_assoc (a ⊞ b), ← h2]
        rw [hhalf_eq]
        have h1lt2 : fone ≺ (fone ⊞ fone : F) := by
          have := fadd_lt_add_left (fone : F) fzero_lt_one; rw [fadd_zero] at this; exact this
        have hinv_lt1 : finv (fone ⊞ fone : F) ≺ fone := by
          have := fmul_lt_mul_of_pos_right h1lt2 (finv_pos ftwo_pos)
          rw [fone_mul, fmul_inv_cancel hnz2] at this; exact this
        have h3 := fmul_lt_mul_of_pos_right hinv_lt1 hamb_pos
        rw [fone_mul] at h3; exact h3
      rw [← fsub_pos]
      have hident : ((fone ⊞ fone) ⊠ b ⊞ a ⊠ (fone ⊟ eps)) ⊟ b ⊠ ((fone ⊞ fone) ⊞ (fone ⊞ eps)) =
          (a ⊟ b) ⊟ (a ⊞ b) ⊠ eps := by
        simp only [fleft_distrib, fright_distrib, fmul_sub, fone_mul, fmul_one]
        unfold fsub; simp only [fneg_add]
        generalize a ⊠ eps = AE; generalize b ⊠ eps = BE
        -- Goal: ((b + b) + (a + -AE)) + ((-b + -b) + (-b + -BE)) = (a + -b) + (-AE + -BE)
        rw [fadd_assoc (b ⊞ b) (a ⊞ fneg AE), ← fadd_assoc (a ⊞ fneg AE) (fneg b ⊞ fneg b),
            fadd_comm (a ⊞ fneg AE) (fneg b ⊞ fneg b),
            fadd_assoc (fneg b ⊞ fneg b) (a ⊞ fneg AE),
            ← fadd_assoc (b ⊞ b) (fneg b ⊞ fneg b)]
        have hbb0 : (b ⊞ b) ⊞ (fneg b ⊞ fneg b) = fzero := by
          rw [fadd_assoc b b (fneg b ⊞ fneg b), ← fadd_assoc b (fneg b) (fneg b),
              fadd_right_neg, fzero_add, fadd_right_neg]
        rw [hbb0, fzero_add, fadd_assoc a (fneg AE), ← fadd_assoc (fneg AE) (fneg b),
            fadd_comm (fneg AE) (fneg b), fadd_assoc (fneg b) (fneg AE) (fneg BE),
            ← fadd_assoc a (fneg b) (fneg AE ⊞ fneg BE)]
      rw [hident]; exact fsub_pos.mpr hstep
    -- Now assemble LHS <= (2b^3) * (b*(3+eps)) * L^(2n-2) < (2b^3) * (2b + a*(1-eps)) * L^(2n-2) <= RHS!
    dsimp only []
    have hE_n := hE_eq n; have hE_m := hE_eq (n - 1); have hE_p := hE_eq (n - 2)
    change ((fpow L n ⊞ fpow r1 n) ⊞ (fpow L n ⊞ fpow r2 n)) ⊠ ((b ⊠ b) ⊠ (b ⊠ b) ⊠ (fpow L (n - 2) ⊞ fpow r1 (n - 2))) ⊟
           ((b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1)) ⊞ (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1))) ⊠
           ((b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1))) ≺ fzero
    rw [hE_n, hE_m, hE_p]
    have hLHS_le : ((fone ⊞ fone) ⊠ fpow L n ⊞ (fpow L n ⊞ fpow r2 n)) ⊠
        ((b ⊠ b) ⊠ (b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 2))) ≼
        ((fone ⊞ fone) ⊠ ((b ⊠ b) ⊠ b)) ⊠ (b ⊠ ((fone ⊞ fone) ⊞ (fone ⊞ eps))) ⊠
        (fpow L (n - 1) ⊠ fpow L (n - 1)) := by
      have hsum_ub : (fone ⊞ fone) ⊠ fpow L n ⊞ (fpow L n ⊞ fpow r2 n) ≼
          ((fone ⊞ fone) ⊞ (fone ⊞ eps)) ⊠ fpow L n := by
        rw [fright_distrib (fone ⊞ fone) (fone ⊞ eps) (fpow L n)]; exact fadd_le_add_left _ hOn_ub
      have hfac_nn : fzero ≼ (b ⊠ b) ⊠ (b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 2)) :=
        fmul_nonneg (fmul_nonneg (fsq_nonneg b) (fsq_nonneg b)) (fmul_nonneg (fle_of_lt ftwo_pos) (fpow_nonneg (fle_of_lt hL_pos) _))
      have h1 := fmul_le_mul_of_nonneg_right hsum_ub hfac_nn
      have hrearr : (((fone ⊞ fone) ⊞ (fone ⊞ eps)) ⊠ fpow L n) ⊠
          ((b ⊠ b) ⊠ (b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 2))) =
          ((fone ⊞ fone) ⊠ ((b ⊠ b) ⊠ b)) ⊠ (b ⊠ ((fone ⊞ fone) ⊞ (fone ⊞ eps))) ⊠
          (fpow L (n - 1) ⊠ fpow L (n - 1)) := by
        rw [← hLpow_bal n hn_ge2]
        generalize ((fone ⊞ fone) ⊞ (fone ⊞ eps)) = S; generalize (fone ⊞ fone : F) = T
        generalize fpow L n = Pn; generalize fpow L (n - 2) = Pp
        have hb4 : (b ⊠ b) ⊠ (b ⊠ b) = ((b ⊠ b) ⊠ b) ⊠ b := (fmul_assoc (b ⊠ b) b b).symm
        rw [hb4]; generalize ((b ⊠ b) ⊠ b) = B3
        rw [fmul_assoc S Pn, fmul_comm Pn ((B3 ⊠ b) ⊠ (T ⊠ Pp)),
            fmul_assoc (B3 ⊠ b) (T ⊠ Pp) Pn, fmul_assoc T Pp Pn, fmul_comm Pp Pn,
            ← fmul_assoc (B3 ⊠ b) T (Pn ⊠ Pp),
            ← fmul_assoc S ((B3 ⊠ b) ⊠ T) (Pn ⊠ Pp)]
        apply congrArg (fun z => z ⊠ (Pn ⊠ Pp))
        rw [fmul_comm (B3 ⊠ b) T, ← fmul_assoc T B3 b,
            fmul_comm S ((T ⊠ B3) ⊠ b), fmul_assoc (T ⊠ B3) b S]
      rw [hrearr] at h1; exact h1
    have hRHS_ge : ((fone ⊞ fone) ⊠ ((b ⊠ b) ⊠ b)) ⊠ ((fone ⊞ fone) ⊠ b ⊞ a ⊠ (fone ⊟ eps)) ⊠
        (fpow L (n - 1) ⊠ fpow L (n - 1)) ≼
        ((b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1)) ⊞ (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1))) ⊠
        ((b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1))) := by
      have hab_nn : fzero ≼ a ⊠ b := fmul_nonneg (fle_of_lt ha) (fle_of_lt hb)
      have h1 : (b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1)) ⊞ (a ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) ≼
          (b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1)) ⊞ (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1)) :=
        fadd_le_add_left _ (fmul_le_mul_of_nonneg_left hOm_lb hab_nn)
      have hfac_nn : fzero ≼ (b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1)) :=
        fmul_nonneg (fsq_nonneg b) (fmul_nonneg (fle_of_lt ftwo_pos) (fpow_nonneg (fle_of_lt hL_pos) _))
      have h2 := fmul_le_mul_of_nonneg_right h1 hfac_nn
      have hrearr : ((b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1)) ⊞ (a ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1))) ⊠
          ((b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1))) =
          ((fone ⊞ fone) ⊠ ((b ⊠ b) ⊠ b)) ⊠ ((fone ⊞ fone) ⊠ b ⊞ a ⊠ (fone ⊟ eps)) ⊠
          (fpow L (n - 1) ⊠ fpow L (n - 1)) := by
        generalize (fone ⊞ fone : F) = T; generalize (fone ⊟ eps) = M; generalize fpow L (n - 1) = P
        have hleft : (b ⊠ b) ⊠ (T ⊠ P) ⊞ (a ⊠ b) ⊠ (M ⊠ P) = (b ⊠ (T ⊠ b ⊞ a ⊠ M)) ⊠ P := by
          rw [fleft_distrib, fright_distrib, fmul_assoc b (T ⊠ b) P, fmul_assoc b (a ⊠ M) P]
          congr 1
          · rw [fmul_comm T b, fmul_assoc b b (T ⊠ P), ← fmul_assoc b T P]
          · rw [fmul_comm a b, fmul_assoc b a (M ⊠ P), ← fmul_assoc a M P]
        rw [hleft]
        generalize (T ⊠ b ⊞ a ⊠ M) = W
        rw [fmul_assoc (b ⊠ W) P, fmul_comm P ((b ⊠ b) ⊠ (T ⊠ P)),
            fmul_assoc (b ⊠ b) (T ⊠ P) P, fmul_assoc T P P,
            ← fmul_assoc (b ⊠ b) T (P ⊠ P), ← fmul_assoc (b ⊠ W) ((b ⊠ b) ⊠ T) (P ⊠ P)]
        apply congrArg (fun z => z ⊠ (P ⊠ P))
        rw [fmul_comm (b ⊠ b) T, fmul_comm (b ⊠ W) (T ⊠ (b ⊠ b)),
            ← fmul_assoc (T ⊠ (b ⊠ b)) b W, fmul_assoc T (b ⊠ b) b]
      rw [hrearr] at h2; exact h2
    have hmid := fmul_lt_mul_of_pos_right (fmul_lt_mul_of_pos_left hcoeff_lt h2b3_pos) hL2_pos
    have hlt_all := flt_of_le_of_lt hLHS_le (flt_of_lt_of_le hmid hRHS_ge)
    have hsub := fadd_lt_add_right (fneg (((b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1)) ⊞
        (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1))) ⊠
        ((b ⊠ b) ⊠ ((fone ⊞ fone) ⊠ fpow L (n - 1))))) hlt_all
    rw [fadd_right_neg] at hsub; exact hsub
  | inr hdnz =>
    -- Case d > 0: BOTH |r1| < L and |r2| < L!
    have hd_pos : fzero ≺ d := flt_of_le_of_ne hd (Ne.symm hdnz)
    have hv_pos : fzero ≺ v := fadd_pos (fmul_pos hc hd_pos) (fmul_pos hc hd_pos)
    have hr1_lt : fabs r1 ≺ L := by
      rw [fabs_lt_iff]; constructor
      · rw [← fsub_pos]; unfold r1 L fsub
        rw [fneg_neg, fadd_assoc u (fneg v) (u ⊞ v), fadd_comm (fneg v) (u ⊞ v),
            fadd_assoc u v (fneg v), fadd_right_neg, fadd_zero]
        exact fadd_pos hu_pos hu_pos
      · rw [← fsub_pos]; unfold L r1 fsub
        rw [fneg_add, fneg_neg, fadd_assoc u v, ← fadd_assoc v (fneg u) v,
            fadd_comm v (fneg u), ← fadd_assoc u (fneg u ⊞ v) v, ← fadd_assoc u (fneg u) v,
            fadd_right_neg, fzero_add]
        exact fadd_pos hv_pos hv_pos
    have hab_pos : fzero ≺ a ⊞ b := fadd_pos ha hb
    have hamb_pos : fzero ≺ a ⊟ b := fsub_pos.mpr hba
    let c8 : F := ((fone ⊞ fone) ⊠ (fone ⊞ fone)) ⊠ (fone ⊞ fone)
    have hc8_pos : fzero ≺ c8 := fmul_pos ffour_pos ftwo_pos
    let eps : F := (a ⊟ b) ⊘ (c8 ⊠ (a ⊞ b))
    have heps_pos : fzero ≺ eps := fmul_pos hamb_pos (finv_pos (fmul_pos hc8_pos hab_pos))
    obtain ⟨K1, hK1⟩ := fpow_ratio_ge (fabs_nonneg r1) hr1_lt heps_pos
    obtain ⟨K2, hK2⟩ := fpow_ratio_ge (fabs_nonneg r2) hr2_lt heps_pos
    let k : Nat := K1 + K2 + 1
    have hk_pos : 0 < k := by omega
    let n : Nat := 2 * k
    have hn_ge2 : 2 ≤ n := by omega
    let C1 : Vertex 2 n → Bool := fun s => s.1.val == 0 && s.2.val == 0
    let C2 : Vertex 2 n → Bool := fun s => s.2.val == 1
    refine ⟨k, hk_pos, C1, C2, ?_⟩
    rw [hcov_formula k hk_pos]
    -- Show eps < 1 (in fact c8 * (a + b) * eps = a - b < a + b < c8 * (a + b))!
    have heps_mul : (c8 ⊠ (a ⊞ b)) ⊠ eps = a ⊟ b := by
      unfold eps fdiv
      rw [fmul_comm (c8 ⊠ (a ⊞ b)), fmul_assoc (a ⊟ b), fmul_comm (finv _),
          fmul_inv_cancel (Ne.symm (fne_of_lt (fmul_pos hc8_pos hab_pos))), fmul_one]
    have heps_lt1 : eps ≺ fone := by
      have h1lt8 : fone ≺ c8 := by
        have h12 : fone ≺ (fone ⊞ fone : F) := by
          have := fadd_lt_add_left (fone : F) fzero_lt_one; rw [fadd_zero] at this; exact this
        have h14 : fone ≺ (fone ⊞ fone) ⊠ (fone ⊞ fone : F) := by
          have := fmul_lt_mul_of_pos_right h12 ftwo_pos; rw [fone_mul] at this; exact flt_trans h12 this
        have h := fmul_lt_mul_of_pos_right h14 ftwo_pos; rw [fone_mul] at h; exact flt_trans h12 h
      have hlt1 : a ⊟ b ≺ a ⊞ b := by
        rw [← fsub_pos]; unfold fsub; rw [fneg_add, fneg_neg, fadd_assoc a b,
            ← fadd_assoc b (fneg a) b, fadd_comm b (fneg a), ← fadd_assoc a (fneg a ⊞ b) b,
            ← fadd_assoc a (fneg a) b, fadd_right_neg, fzero_add]
        exact fadd_pos hb hb
      have hlt2 : a ⊞ b ≺ c8 ⊠ (a ⊞ b) := by
        have := fmul_lt_mul_of_pos_right h1lt8 hab_pos; rw [fone_mul] at this; exact this
      have hlt3 : (c8 ⊠ (a ⊞ b)) ⊠ eps ≺ (c8 ⊠ (a ⊞ b)) ⊠ fone := by
        rw [heps_mul, fmul_one]; exact flt_trans hlt1 hlt2
      have hmul := fmul_lt_mul_of_pos_left hlt3 (finv_pos (fmul_pos hc8_pos hab_pos))
      have hnz8 : c8 ⊠ (a ⊞ b) ≠ fzero := Ne.symm (fne_of_lt (fmul_pos hc8_pos hab_pos))
      have hl : finv (c8 ⊠ (a ⊞ b)) ⊠ (c8 ⊠ (a ⊞ b) ⊠ eps) = eps := by
        rw [← fmul_assoc, fmul_comm (finv _), fmul_inv_cancel hnz8, fone_mul]
      have hr : finv (c8 ⊠ (a ⊞ b)) ⊠ (c8 ⊠ (a ⊞ b) ⊠ fone) = fone := by
        rw [← fmul_assoc, fmul_comm (finv _), fmul_inv_cancel hnz8, fone_mul]
      rw [hl, hr] at hmul; exact hmul
    -- Bounds on E m, O m for m >= n - 2 >= K1, K2!
    have hE_ub : ∀ m, n - 2 ≤ m → fpow L m ⊞ fpow r1 m ≼ (fone ⊞ eps) ⊠ fpow L m := fun m hm => by
      have h1 := fle_trans (fpow_abs_bound (fle_refl (fabs r1)) m).2 (fle_of_lt (hK1 m (by omega)))
      rw [fright_distrib, fone_mul]; exact fadd_le_add_left _ h1
    have hO_ub : ∀ m, n - 2 ≤ m → fpow L m ⊞ fpow r2 m ≼ (fone ⊞ eps) ⊠ fpow L m := fun m hm => by
      have h1 := fle_trans (fpow_abs_bound (fle_refl (fabs r2)) m).2 (fle_of_lt (hK2 m (by omega)))
      rw [fright_distrib, fone_mul]; exact fadd_le_add_left _ h1
    have hE_lb : ∀ m, n - 2 ≤ m → (fone ⊟ eps) ⊠ fpow L m ≼ fpow L m ⊞ fpow r1 m := fun m hm => by
      have h1 := fle_trans (fneg_le_neg (fle_of_lt (hK1 m (by omega)))) (fpow_abs_bound (fle_refl (fabs r1)) m).1
      rw [fsub_mul, fone_mul]; exact fadd_le_add_left _ h1
    have hO_lb : ∀ m, n - 2 ≤ m → (fone ⊟ eps) ⊠ fpow L m ≼ fpow L m ⊞ fpow r2 m := fun m hm => by
      have h1 := fle_trans (fneg_le_neg (fle_of_lt (hK2 m (by omega)))) (fpow_abs_bound (fle_refl (fabs r2)) m).1
      rw [fsub_mul, fone_mul]; exact fadd_le_add_left _ h1
    have hE_nn : ∀ m, n - 2 ≤ m → fzero ≼ fpow L m ⊞ fpow r1 m := fun m hm =>
      fle_trans (fmul_nonneg (fle_of_lt (fsub_pos.mpr heps_lt1)) (fpow_nonneg (fle_of_lt hL_pos) m)) (hE_lb m hm)
    -- Strict inequality: (2b) * (1+eps)^2 < (a+b) * (1-eps)^2!
    have hcoeff_lt : ((fone ⊞ fone) ⊠ b) ⊠ ((fone ⊞ eps) ⊠ (fone ⊞ eps)) ≺
        (a ⊞ b) ⊠ ((fone ⊟ eps) ⊠ (fone ⊟ eps)) := by
      -- (1 + eps)^2 = 1 + 2eps + eps^2 < 1 + 3eps (since 0 < eps < 1)
      have h1pe2 : (fone ⊞ eps) ⊠ (fone ⊞ eps) ≺ fone ⊞ ((fone ⊞ fone) ⊞ fone) ⊠ eps := by
        have he2 : eps ⊠ eps ≺ eps := by
          have := fmul_lt_mul_of_pos_left heps_lt1 heps_pos; rw [fmul_one] at this; exact this
        have hexp : (fone ⊞ eps) ⊠ (fone ⊞ eps) = fone ⊞ ((fone ⊞ fone) ⊠ eps ⊞ eps ⊠ eps) := by
          simp only [fleft_distrib, fright_distrib, fone_mul, fmul_one]
          rw [fadd_assoc fone eps (eps ⊞ eps ⊠ eps), ← fadd_assoc eps eps (eps ⊠ eps)]
        have hrhs : fone ⊞ ((fone ⊞ fone) ⊞ fone) ⊠ eps = fone ⊞ ((fone ⊞ fone) ⊠ eps ⊞ eps) := by
          rw [fright_distrib, fone_mul]
        rw [hexp, hrhs]
        exact fadd_lt_add_left fone (fadd_lt_add_left _ he2)
      -- (1 - eps)^2 = 1 - 2eps + eps^2 > 1 - 2eps
      have h1me2 : fone ⊟ (fone ⊞ fone) ⊠ eps ≺ (fone ⊟ eps) ⊠ (fone ⊟ eps) := by
        have hexp : (fone ⊟ eps) ⊠ (fone ⊟ eps) = (fone ⊟ (fone ⊞ fone) ⊠ eps) ⊞ eps ⊠ eps := by
          unfold fsub; simp only [fleft_distrib, fright_distrib, fmul_neg, fneg_mul, fneg_neg, fone_mul, fmul_one, fneg_add]
          rw [fadd_assoc fone (fneg eps) (fneg eps ⊞ eps ⊠ eps), ← fadd_assoc (fneg eps) (fneg eps) (eps ⊠ eps),
              ← fadd_assoc fone (fneg eps ⊞ fneg eps) (eps ⊠ eps)]
        rw [hexp]
        have := fadd_lt_add_left (fone ⊟ (fone ⊞ fone) ⊠ eps) (fmul_pos heps_pos heps_pos)
        rw [fadd_zero] at this; exact this
      -- And 2b * (1 + 3eps) < (a + b) * (1 - 2eps) since (2a + 8b) eps < 8(a + b) eps = a - b!
      have hmid_lt : ((fone ⊞ fone) ⊠ b) ⊠ (fone ⊞ ((fone ⊞ fone) ⊞ fone) ⊠ eps) ≺
          (a ⊞ b) ⊠ (fone ⊟ (fone ⊞ fone) ⊠ eps) := by
        rw [← fsub_pos]
        -- RHS - LHS = (a - b) - (2a + 8b) eps!
        -- Show (2a + 8b) eps < 8(a + b) eps = a - b!
        have h8ab_gt : ((fone ⊞ fone) ⊠ a ⊞ c8 ⊠ b) ≺ c8 ⊠ (a ⊞ b) := by
          rw [fleft_distrib]
          apply fadd_lt_add_right
          have h2lt8 : (fone ⊞ fone : F) ≺ c8 := by
            unfold c8
            have h14 : fone ≺ (fone ⊞ fone) ⊠ (fone ⊞ fone : F) := by
              have h12 : fone ≺ (fone ⊞ fone : F) := by
                have := fadd_lt_add_left (fone : F) fzero_lt_one; rw [fadd_zero] at this; exact this
              have := fmul_lt_mul_of_pos_right h12 ftwo_pos; rw [fone_mul] at this; exact flt_trans h12 this
            have := fmul_lt_mul_of_pos_right h14 ftwo_pos; rw [fone_mul] at this; exact this
          exact fmul_lt_mul_of_pos_right h2lt8 ha
        have h2a8b_eps : ((fone ⊞ fone) ⊠ a ⊞ c8 ⊠ b) ⊠ eps ≺ a ⊟ b := by
          rw [← heps_mul]; exact fmul_lt_mul_of_pos_right h8ab_gt heps_pos
        have hident : (a ⊞ b) ⊠ (fone ⊟ (fone ⊞ fone) ⊠ eps) ⊟
            ((fone ⊞ fone) ⊠ b) ⊠ (fone ⊞ ((fone ⊞ fone) ⊞ fone) ⊠ eps) =
            (a ⊟ b) ⊟ ((fone ⊞ fone) ⊠ a ⊞ c8 ⊠ b) ⊠ eps := by
          have hc62 : (fone ⊞ fone) ⊠ ((fone ⊞ fone) ⊞ fone) ⊞ (fone ⊞ fone : F) = c8 := by
            unfold c8
            simp only [fleft_distrib, fmul_one]
            generalize (fone ⊞ fone : F) = t
            rw [fadd_assoc (t ⊞ t) t t]
          have hsub_b : (a ⊞ b) ⊟ (fone ⊞ fone) ⊠ b = a ⊟ b := by
            rw [fright_distrib, fone_mul]; unfold fsub
            rw [fneg_add, fadd_assoc a b, ← fadd_assoc b (fneg b), fadd_right_neg, fzero_add]
          rw [fmul_sub, fleft_distrib ((fone ⊞ fone) ⊠ b), fmul_one, fmul_one]
          have hcomb : (a ⊞ b) ⊠ ((fone ⊞ fone) ⊠ eps) ⊞ ((fone ⊞ fone) ⊠ b) ⊠ (((fone ⊞ fone) ⊞ fone) ⊠ eps) =
              ((fone ⊞ fone) ⊠ a ⊞ c8 ⊠ b) ⊠ eps := by
            rw [fright_distrib a b ((fone ⊞ fone) ⊠ eps),
                ← fmul_assoc a (fone ⊞ fone) eps, fmul_comm a (fone ⊞ fone),
                ← fmul_assoc b (fone ⊞ fone) eps, fmul_comm b (fone ⊞ fone),
                ← fmul_assoc ((fone ⊞ fone) ⊠ b) ((fone ⊞ fone) ⊞ fone) eps,
                fmul_assoc (fone ⊞ fone) b ((fone ⊞ fone) ⊞ fone),
                fmul_comm b ((fone ⊞ fone) ⊞ fone),
                ← fmul_assoc (fone ⊞ fone) ((fone ⊞ fone) ⊞ fone) b,
                fadd_assoc ((fone ⊞ fone) ⊠ a ⊠ eps),
                ← fright_distrib ((fone ⊞ fone) ⊠ b) (((fone ⊞ fone) ⊠ ((fone ⊞ fone) ⊞ fone)) ⊠ b) eps,
                fadd_comm ((fone ⊞ fone) ⊠ b),
                ← fright_distrib ((fone ⊞ fone) ⊠ ((fone ⊞ fone) ⊞ fone)) (fone ⊞ fone) b,
                hc62, ← fright_distrib]
          rw [← hsub_b, ← hcomb]
          generalize (a ⊞ b) ⊠ ((fone ⊞ fone) ⊠ eps) = Y1
          generalize ((fone ⊞ fone) ⊠ b) ⊠ (((fone ⊞ fone) ⊞ fone) ⊠ eps) = Y2
          generalize (a ⊞ b) = X1; generalize (fone ⊞ fone) ⊠ b = X2
          unfold fsub; simp only [fneg_add]
          rw [fadd_assoc X1 (fneg Y1), ← fadd_assoc (fneg Y1) (fneg X2), fadd_comm (fneg Y1) (fneg X2),
              fadd_assoc (fneg X2) (fneg Y1) (fneg Y2), ← fadd_assoc X1 (fneg X2) (fneg Y1 ⊞ fneg Y2)]
        rw [hident]; exact fsub_pos.mpr h2a8b_eps
      have h1 := fmul_lt_mul_of_pos_left h1pe2 (fmul_pos ftwo_pos hb)
      have h2 := fmul_lt_mul_of_pos_left h1me2 hab_pos
      exact flt_trans h1 (flt_trans hmid_lt h2)
    -- Now assemble LHS <= b^3 * (2b (1+eps)^2) * L^(2n-2) < b^3 * ((a+b)(1-eps)^2) * L^(2n-2) <= RHS!
    have hL2_pos : fzero ≺ fpow L (n - 1) ⊠ fpow L (n - 1) := fmul_pos (fpow_pos hL_pos _) (fpow_pos hL_pos _)
    have hb3_pos : fzero ≺ (b ⊠ b) ⊠ b := fmul_pos (fmul_pos hb hb) hb
    have hLHS_le : ((fpow L n ⊞ fpow r1 n) ⊞ (fpow L n ⊞ fpow r2 n)) ⊠
        ((b ⊠ b) ⊠ (b ⊠ b) ⊠ (fpow L (n - 2) ⊞ fpow r1 (n - 2))) ≼
        ((b ⊠ b) ⊠ b) ⊠ (((fone ⊞ fone) ⊠ b) ⊠ ((fone ⊞ eps) ⊠ (fone ⊞ eps))) ⊠
        (fpow L (n - 1) ⊠ fpow L (n - 1)) := by
      have hZ_ub : (fpow L n ⊞ fpow r1 n) ⊞ (fpow L n ⊞ fpow r2 n) ≼
          ((fone ⊞ fone) ⊠ (fone ⊞ eps)) ⊠ fpow L n := by
        have h1 := fadd_le_add (hE_ub n (by omega)) (hO_ub n (by omega))
        have h2 : (fone ⊞ eps) ⊠ fpow L n ⊞ (fone ⊞ eps) ⊠ fpow L n =
            ((fone ⊞ fone) ⊠ (fone ⊞ eps)) ⊠ fpow L n := by
          rw [fmul_assoc (fone ⊞ fone) (fone ⊞ eps) (fpow L n),
              fright_distrib fone fone ((fone ⊞ eps) ⊠ fpow L n), fone_mul]
        rw [h2] at h1; exact h1
      have hZ12_ub : (b ⊠ b) ⊠ (b ⊠ b) ⊠ (fpow L (n - 2) ⊞ fpow r1 (n - 2)) ≼
          (b ⊠ b) ⊠ (b ⊠ b) ⊠ ((fone ⊞ eps) ⊠ fpow L (n - 2)) :=
        fmul_le_mul_of_nonneg_left (hE_ub (n - 2) (by omega)) (fmul_nonneg (fsq_nonneg b) (fsq_nonneg b))
      have hZ12_nn : fzero ≼ (b ⊠ b) ⊠ (b ⊠ b) ⊠ (fpow L (n - 2) ⊞ fpow r1 (n - 2)) :=
        fmul_nonneg (fmul_nonneg (fsq_nonneg b) (fsq_nonneg b)) (hE_nn (n - 2) (by omega))
      have hZ_ub_nn : fzero ≼ ((fone ⊞ fone) ⊠ (fone ⊞ eps)) ⊠ fpow L n :=
        fmul_nonneg (fmul_nonneg (fle_of_lt ftwo_pos) (fle_of_lt (fadd_pos fzero_lt_one heps_pos))) (fpow_nonneg (fle_of_lt hL_pos) n)
      have hprod_le := fle_trans (fmul_le_mul_of_nonneg_right hZ_ub hZ12_nn)
                                 (fmul_le_mul_of_nonneg_left hZ12_ub hZ_ub_nn)
      have hrearr : (((fone ⊞ fone) ⊠ (fone ⊞ eps)) ⊠ fpow L n) ⊠
          ((b ⊠ b) ⊠ (b ⊠ b) ⊠ ((fone ⊞ eps) ⊠ fpow L (n - 2))) =
          ((b ⊠ b) ⊠ b) ⊠ (((fone ⊞ fone) ⊠ b) ⊠ ((fone ⊞ eps) ⊠ (fone ⊞ eps))) ⊠
          (fpow L (n - 1) ⊠ fpow L (n - 1)) := by
        rw [← hLpow_bal n hn_ge2]
        have hb4 : (b ⊠ b) ⊠ (b ⊠ b) = ((b ⊠ b) ⊠ b) ⊠ b := (fmul_assoc (b ⊠ b) b b).symm
        rw [hb4]
        generalize ((b ⊠ b) ⊠ b) = B3; generalize (fone ⊞ fone : F) = T; generalize (fone ⊞ eps) = P
        generalize fpow L n = Ln; generalize fpow L (n - 2) = Lp
        rw [fmul_assoc (T ⊠ P) Ln, fmul_comm Ln ((B3 ⊠ b) ⊠ (P ⊠ Lp)),
            fmul_assoc (B3 ⊠ b) (P ⊠ Lp) Ln, fmul_assoc P Lp Ln, fmul_comm Lp Ln,
            ← fmul_assoc (B3 ⊠ b) P (Ln ⊠ Lp),
            ← fmul_assoc (T ⊠ P) ((B3 ⊠ b) ⊠ P) (Ln ⊠ Lp)]
        apply congrArg (fun z => z ⊠ (Ln ⊠ Lp))
        rw [fmul_comm (T ⊠ P), fmul_assoc (B3 ⊠ b) P (T ⊠ P),
            fmul_comm P (T ⊠ P), fmul_assoc T P P,
            fmul_assoc B3 b (T ⊠ (P ⊠ P)), ← fmul_assoc b T (P ⊠ P), fmul_comm b T]
      rw [hrearr] at hprod_le; exact hprod_le
    have hRHS_ge : ((b ⊠ b) ⊠ b) ⊠ ((a ⊞ b) ⊠ ((fone ⊟ eps) ⊠ (fone ⊟ eps))) ⊠
        (fpow L (n - 1) ⊠ fpow L (n - 1)) ≼
        ((b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1)) ⊞ (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1))) ⊠
        ((b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1))) := by
      have hZ1_lb : (b ⊠ (a ⊞ b)) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) ≼
          (b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1)) ⊞ (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1)) := by
        have h1 := fadd_le_add (fmul_le_mul_of_nonneg_left (hE_lb (n - 1) (by omega)) (fsq_nonneg b))
                               (fmul_le_mul_of_nonneg_left (hO_lb (n - 1) (by omega)) (fmul_nonneg (fle_of_lt ha) (fle_of_lt hb)))
        have heq : (b ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) ⊞ (a ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) =
            (b ⊠ (a ⊞ b)) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) := by
          rw [← fright_distrib, fleft_distrib, fmul_comm a b, fadd_comm (b ⊠ b)]
        rw [← heq]; exact h1
      have hZ2_lb : (b ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) ≼
          (b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1)) :=
        fmul_le_mul_of_nonneg_left (hE_lb (n - 1) (by omega)) (fsq_nonneg b)
      have hM_nn : fzero ≼ (fone ⊟ eps) ⊠ fpow L (n - 1) :=
        fmul_nonneg (fle_of_lt (fsub_pos.mpr heps_lt1)) (fpow_nonneg (fle_of_lt hL_pos) _)
      have hZ2_lb_nn : fzero ≼ (b ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1)) :=
        fmul_nonneg (fsq_nonneg b) hM_nn
      have hZ1_nn : fzero ≼ (b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1)) ⊞ (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1)) :=
        fle_trans (fmul_nonneg (fmul_nonneg (fle_of_lt hb) (fle_of_lt hab_pos)) hM_nn) hZ1_lb
      have hprod_ge := fle_trans (fmul_le_mul_of_nonneg_right hZ1_lb hZ2_lb_nn)
                                 (fmul_le_mul_of_nonneg_left hZ2_lb hZ1_nn)
      have hrearr : ((b ⊠ (a ⊞ b)) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1))) ⊠
          ((b ⊠ b) ⊠ ((fone ⊟ eps) ⊠ fpow L (n - 1))) =
          ((b ⊠ b) ⊠ b) ⊠ ((a ⊞ b) ⊠ ((fone ⊟ eps) ⊠ (fone ⊟ eps))) ⊠
          (fpow L (n - 1) ⊠ fpow L (n - 1)) := by
        generalize (a ⊞ b) = S; generalize (fone ⊟ eps) = M; generalize fpow L (n - 1) = P
        rw [fmul_assoc (b ⊠ S) (M ⊠ P), fmul_comm (M ⊠ P) ((b ⊠ b) ⊠ (M ⊠ P)),
            fmul_assoc (b ⊠ b) (M ⊠ P) (M ⊠ P)]
        have hMP2 : (M ⊠ P) ⊠ (M ⊠ P) = (M ⊠ M) ⊠ (P ⊠ P) := by
          rw [fmul_assoc, ← fmul_assoc P M P, fmul_comm P M, fmul_assoc, ← fmul_assoc]
        rw [hMP2, ← fmul_assoc (b ⊠ S) (b ⊠ b), ← fmul_assoc ((b ⊠ S) ⊠ (b ⊠ b)) (M ⊠ M) (P ⊠ P)]
        apply congrArg (fun z => z ⊠ (P ⊠ P))
        rw [fmul_comm (b ⊠ S) (b ⊠ b), ← fmul_assoc (b ⊠ b) b S, fmul_assoc ((b ⊠ b) ⊠ b) S (M ⊠ M)]
      rw [hrearr] at hprod_ge; exact hprod_ge
    have hmid := fmul_lt_mul_of_pos_right (fmul_lt_mul_of_pos_left hcoeff_lt hb3_pos) hL2_pos
    have hlt_all := flt_of_le_of_lt hLHS_le (flt_of_lt_of_le hmid hRHS_ge)
    have hsub := fadd_lt_add_right (fneg (((b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1)) ⊞
        (a ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r2 (n - 1))) ⊠
        ((b ⊠ b) ⊠ (fpow L (n - 1) ⊞ fpow r1 (n - 1))))) hlt_all
    rw [fadd_right_neg] at hsub; exact hsub


/-! ### Counterexample Family 5: Diagonal Bijection for `(a, 0, c, 0)` on `T_{m,m}` (`4×4` and `3×3`) -/

/-- Support-collapse lemma: if `l1` is a `Nodup` sublist of `Nodup` `l2` and `f` vanishes outside `l1`,
    then `fsum l2 f = fsum l1 f`. -/
theorem fsum_subset_zero {F : Type} [AOF F] {α : Type}
    {l1 l2 : List α} (f : α → F) (hnd1 : l1.Nodup) (hnd2 : l2.Nodup)
    (hsub : ∀ x, x ∈ l1 → x ∈ l2) (hzero : ∀ x, x ∈ l2 → x ∉ l1 → f x = fzero) :
    fsum l2 f = fsum l1 f := by
  let p : α → Bool := fun x => @ite _ (x ∈ l1) (Classical.propDecidable _) true false
  have hp_iff : ∀ x, p x = true ↔ x ∈ l1 := fun x => by
    dsimp only [p]; cases Classical.propDecidable (x ∈ l1) with
    | isTrue h => simp [h]
    | isFalse h => simp [h]
  have hsplit : ∀ l : List α, fsum l f = fsum (l.filter p) f ⊞ fsum (l.filter (fun x => !p x)) f := by
    intro l; induction l with
    | nil => simp [fsum_nil, fadd_zero]
    | cons a t ih =>
      simp only [fsum_cons, List.filter_cons]
      cases hpa : p a with
      | true =>
        simp only [Bool.not_true, Bool.false_eq_true, ite_true, ite_false, fsum_cons, ih]
        rw [fadd_assoc]
      | false =>
        simp only [Bool.not_false, Bool.false_eq_true, ite_true, ite_false, fsum_cons, ih]
        rw [← fadd_assoc (f a) (fsum (List.filter p t) f),
            fadd_comm (f a) (fsum (List.filter p t) f), fadd_assoc]
  have hzero_rest : fsum (l2.filter (fun x => !p x)) f = fzero := by
    have hall0 : ∀ x ∈ l2.filter (fun x => !p x), f x = fzero := by
      intro x hx
      have ⟨hxl2, hnp⟩ := List.mem_filter.mp hx
      apply hzero x hxl2
      intro hxl1
      have hpt := (hp_iff x).mpr hxl1
      rw [hpt] at hnp; cases hnp
    rw [fsum_congr hall0]
    clear hall0; induction (l2.filter (fun x => !p x)) with
    | nil => rfl
    | cons _ t ih => simp [fsum_cons, ih, fzero_add]
  have hperm : (l2.filter p).Perm l1 := by
    have hnd_f : (l2.filter p).Nodup := hnd2.filter p
    exact (List.perm_ext_iff_of_nodup hnd_f hnd1).mpr (fun x => by
      rw [List.mem_filter, hp_iff]
      exact ⟨And.right, fun h => ⟨hsub x h, h⟩⟩)
  rw [hsplit l2, hzero_rest, fadd_zero, fsum_perm hperm]

/-- Diagonal index `(x - y) mod m` on `T_{m,m}`. -/
def diagIdx {m : Nat} (x y : Fin m) : Fin m :=
  ⟨(x.val + m - y.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) x.isLt)⟩

theorem diagIdx_zero {m : Nat} (hm : 0 < m) (x : Fin m) :
    diagIdx x ⟨0, hm⟩ = x := by
  apply Fin.ext; unfold diagIdx; simp only [Nat.sub_zero]
  have hlt := x.isLt
  have hmod : (x.val + m) % m = x.val := by
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]
  exact hmod

theorem diagIdx_pred_left {m : Nat} (x y : Fin m) :
    diagIdx (finPred x) y = finPred (diagIdx x y) := by
  apply Fin.ext; unfold diagIdx finPred
  have hx := x.isLt; have hy := y.isLt
  by_cases hx0 : x.val = 0
  · simp only [hx0, dite_true, Nat.zero_add]
    by_cases hxy : (m - y.val) % m = 0
    · simp only [hxy, dite_true]
      have hy0 : y.val = 0 := by
        by_cases hyz : y.val = 0
        · exact hyz
        · have h1 : 0 < m - y.val := by omega
          have h2 : m - y.val < m := by omega
          rw [Nat.mod_eq_of_lt h2] at hxy; omega
      simp [hy0]
    · simp only [hxy, dite_false]
      have hy_pos : 0 < y.val := by
        by_cases hyz : y.val = 0
        · simp [hyz] at hxy
        · omega
      have h1 : m - 1 + m - y.val = m + (m - y.val - 1) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  · simp only [hx0, dite_false]
    by_cases hxy : (x.val + m - y.val) % m = 0
    · simp only [hxy, dite_true]
      have hyeq : x.val = y.val := by
        have hlt : x.val + m - y.val < 2 * m := by omega
        by_cases hle : y.val ≤ x.val
        · have hsub : x.val + m - y.val = m + (x.val - y.val) := by omega
          rw [hsub, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hxy; omega
        · have hltm : x.val + m - y.val < m := by omega
          rw [Nat.mod_eq_of_lt hltm] at hxy; omega
      have hval : x.val - 1 + m - y.val = m - 1 := by omega
      rw [hval, Nat.mod_eq_of_lt (by omega)]
    · simp only [hxy, dite_false]
      by_cases hlt : y.val < x.val
      · have h1 : x.val - 1 + m - y.val = m + (x.val - y.val - 1) := by omega
        have h2 : x.val + m - y.val = m + (x.val - y.val) := by omega
        rw [h1, h2, Nat.add_mod_left, Nat.add_mod_left,
            Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      · have hgt : x.val < y.val := by
          by_cases heq : x.val = y.val
          · have h3 : x.val + m - y.val = m := by omega
            rw [h3, Nat.mod_self] at hxy; exact absurd rfl hxy
          · omega
        have h1 : x.val - 1 + m - y.val = (x.val + m - y.val) - 1 := by omega
        rw [h1, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]

theorem finPred_val {m : Nat} (i : Fin m) :
    (finPred i).val = if i.val = 0 then m - 1 else i.val - 1 := by
  unfold finPred; by_cases h : i.val = 0 <;> simp [h]

theorem finPred_diagIdx_pred_right {m : Nat} (x y : Fin m) :
    finPred (diagIdx x (finPred y)) = diagIdx x y := by
  apply Fin.ext
  have hd : (finPred (diagIdx x (finPred y))).val =
      if (diagIdx x (finPred y)).val = 0 then m - 1 else (diagIdx x (finPred y)).val - 1 := finPred_val _
  rw [hd]
  have hdv : (diagIdx x (finPred y)).val = (x.val + m - (finPred y).val) % m := rfl
  have hyv : (finPred y).val = if y.val = 0 then m - 1 else y.val - 1 := finPred_val y
  have hx := x.isLt; have hy := y.isLt
  have hgoal_v : (diagIdx x y).val = (x.val + m - y.val) % m := rfl
  rw [hgoal_v]
  generalize (diagIdx x (finPred y)).val = dv at hdv ⊢
  rw [hyv] at hdv
  by_cases hy0 : y.val = 0
  · simp only [hy0, ite_true, Nat.sub_zero] at hdv ⊢
    have h1 : x.val + m - (m - 1) = x.val + 1 := by omega
    rw [h1] at hdv
    by_cases hxlast : x.val + 1 = m
    · rw [hxlast, Nat.mod_self] at hdv
      rw [hdv]; simp only [ite_true]
      rw [Nat.add_mod_right, Nat.mod_eq_of_lt hx]; omega
    · have hltm : x.val + 1 < m := by omega
      rw [Nat.mod_eq_of_lt hltm] at hdv
      rw [hdv, ite_eq_right_iff.mpr (fun yh => by omega), Nat.add_sub_cancel,
          Nat.add_mod_right, Nat.mod_eq_of_lt hx]
  · simp only [hy0, ite_false] at hdv ⊢
    by_cases hlt : y.val ≤ x.val
    · have h1 : x.val + m - (y.val - 1) = m + (x.val - y.val + 1) := by omega
      have h2 : x.val + m - y.val = m + (x.val - y.val) := by omega
      rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)] at hdv
      rw [hdv, h2, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
          ite_eq_right_iff.mpr (fun yh => by omega), Nat.add_sub_cancel]
    · have hgt : x.val < y.val := by omega
      have h1 : x.val + m - (y.val - 1) = (x.val + m - y.val) + 1 := by omega
      rw [h1] at hdv
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hlast : x.val + m - y.val + 1 = m
      · rw [hlast, Nat.mod_self] at hdv; rw [hdv]; simp only [ite_true]; omega
      · rw [Nat.mod_eq_of_lt (by omega)] at hdv
        rw [hdv, ite_eq_right_iff.mpr (fun yh => by omega), Nat.add_sub_cancel]

/-- Construct the diagonal eight-vertex configuration on `T_{m,m}` from `g : Fin m → Bool`. -/
def diagCfg {m : Nat} (g : Fin m → Bool) : EdgeCfg m m := fun e =>
  if !e.1 then g (diagIdx e.2.1 e.2.2) else g (finPred (diagIdx e.2.1 e.2.2))

theorem diagCfg_valid {m : Nat} (g : Fin m → Bool) : isValid8vx (diagCfg g) = true := by
  unfold isValid8vx; rw [List.all_eq_true]; intro s _
  unfold vertexValid diagCfg edgeEast edgeNorth edgeWest edgeSouth
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
             diagIdx_pred_left, finPred_diagIdx_pred_right]
  cases g (diagIdx s.1 s.2) <;> cases g (finPred (diagIdx s.1 s.2)) <;> rfl

theorem diagCfg_vpair {m : Nat} (g : Fin m → Bool) (s : Vertex m m) :
    vpair (diagCfg g) s = if g (diagIdx s.1 s.2) == g (finPred (diagIdx s.1 s.2)) then .A else .C := by
  unfold vpair vtype8 diagCfg edgeEast edgeNorth edgeWest edgeSouth
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
             diagIdx_pred_left, finPred_diagIdx_pred_right]
  cases g (diagIdx s.1 s.2) <;> cases g (finPred (diagIdx s.1 s.2)) <;> rfl

theorem diagCfg_inj {m : Nat} (hm : 0 < m) {g1 g2 : Fin m → Bool}
    (h : diagCfg g1 = diagCfg g2) : g1 = g2 := by
  funext k
  have he := congrFun h (false, k, ⟨0, hm⟩)
  unfold diagCfg at he
  simp only [Bool.not_false, ite_true, diagIdx_zero hm] at he
  exact he

/-- Every valid 8-vertex configuration on `T_{m,m}` with only `A` and `C` vertices is `diagCfg g`. -/
theorem support_AC_diagCfg {m : Nat} (hm : 0 < m) (σ : EdgeCfg m m)
    (hvalid : isValid8vx σ = true)
    (hAC : ∀ s : Vertex m m, vpair σ s = .A ∨ vpair σ s = .C) :
    ∃ g : Fin m → Bool, σ = diagCfg g := by
  have hlocal : ∀ s : Vertex m m,
      σ (edgeEast s) = σ (edgeSouth s) ∧ σ (edgeNorth s) = σ (edgeWest s) := by
    intro s
    have hv : vertexValid σ s = true := (List.all_eq_true.mp hvalid) s (mem_allVertices m m s)
    have hp := hAC s
    unfold vertexValid at hv; unfold vpair vtype8 at hp
    generalize σ (edgeEast s) = e1 at hv hp ⊢
    generalize σ (edgeNorth s) = e2 at hv hp ⊢
    generalize σ (edgeWest s) = e3 at hv hp ⊢
    generalize σ (edgeSouth s) = e4 at hv hp ⊢
    cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> simp_all [localType8, pairOf]
  let g : Fin m → Bool := fun k => σ (false, k, ⟨0, hm⟩)
  have hhoriz : ∀ (yv : Nat) (hylt : yv < m) (x : Fin m),
      σ (false, x, ⟨yv, hylt⟩) = g (diagIdx x ⟨yv, hylt⟩) := by
    intro yv; induction yv with
    | zero =>
      intro hylt x
      rw [diagIdx_zero hm]
    | succ y ih =>
      intro hylt x
      have h1 := (hlocal (x, ⟨y + 1, hylt⟩)).1
      unfold edgeEast edgeSouth at h1
      have hpred : finPred (⟨y + 1, hylt⟩ : Fin m) = ⟨y, by omega⟩ := by
        apply Fin.ext; unfold finPred; simp
      rw [hpred] at h1
      have h2 := (hlocal (x, ⟨y, by omega⟩)).2
      unfold edgeNorth edgeWest at h2
      rw [h1, h2, ih (by omega) (finPred x)]
      congr 1
      apply Fin.ext; unfold diagIdx finPred
      have hx := x.isLt
      by_cases hx0 : x.val = 0
      · simp only [hx0, dite_true, Nat.zero_add]
        have heq : m - 1 + m - y = m + (m - (y + 1)) := by omega
        rw [heq, Nat.add_mod_left]
      · simp only [hx0, dite_false]
        have heq : x.val - 1 + m - y = x.val + m - (y + 1) := by omega
        rw [heq]
  refine ⟨g, funext fun e => ?_⟩
  rcases e with ⟨dir, x, y⟩
  cases dir with
  | false =>
    unfold diagCfg; simp only [Bool.not_false, ite_true]
    exact hhoriz y.val y.isLt x
  | true =>
    unfold diagCfg; simp only [Bool.not_true, Bool.false_eq_true, ite_false]
    have h2 := (hlocal (x, y)).2
    unfold edgeNorth edgeWest at h2
    have h3 := hhoriz y.val y.isLt (finPred x)
    have hy_eta : (⟨y.val, y.isLt⟩ : Fin m) = y := rfl
    rw [hy_eta] at h3
    rw [h2, h3, diagIdx_pred_left]

/-- Exact sum collapse for `(a, 0, c, 0)` on `T_{m,m}` to the `2^m` diagonal functions `g : Fin m → Bool`. -/
theorem fsum_AC_eq_diagSum {m : Nat} (hm : 0 < m) (a c : F) (ev : EdgeCfg m m → Bool) :
    fsum (allEdgeCfgs m m) (fun σ => if ev σ then cfgWeight a fzero c fzero σ else fzero) =
    fsum (allBoolFuns (allFin m)) (fun g => if ev (diagCfg g) then cfgWeight a fzero c fzero (diagCfg g) else fzero) := by
  let l1 := (allBoolFuns (allFin m)).map diagCfg
  have hnd1 : l1.Nodup :=
    nodup_map_on (nodup_allBoolFuns (allFin m) (nodup_allFin m))
      (fun g1 _ g2 _ h => diagCfg_inj hm h)
  have hsub : ∀ σ, σ ∈ l1 → σ ∈ allEdgeCfgs m m := fun σ _ => mem_allEdgeCfgs m m σ
  have hzero : ∀ σ, σ ∈ allEdgeCfgs m m → σ ∉ l1 →
      (if ev σ then cfgWeight a fzero c fzero σ else fzero) = fzero := by
    intro σ _ hnotin
    cases hev : ev σ with
    | false => rfl
    | true =>
      simp only [ite_true]
      cases hv : isValid8vx σ with
      | false => unfold cfgWeight; rw [hv]; rfl
      | true =>
        cases Classical.em (∀ s : Vertex m m, vpair σ s = .A ∨ vpair σ s = .C) with
        | inl hAC =>
          obtain ⟨g, rfl⟩ := support_AC_diagCfg hm σ hv hAC
          have hg_mem : g ∈ allBoolFuns (allFin m) :=
            mem_allBoolFuns (allFin m) g (fun x hx => absurd (mem_allFin m x) hx)
          exact absurd (List.mem_map.mpr ⟨g, hg_mem, rfl⟩) hnotin
        | inr hnotAC =>
          have hex : ∃ s : Vertex m m, vpair σ s ≠ .A ∧ vpair σ s ≠ .C := by
            apply Classical.byContradiction; intro hno
            apply hnotAC; intro s
            cases hps : vpair σ s with
            | A => exact Or.inl rfl
            | C => exact Or.inr rfl
            | B => exact absurd ⟨s, by simp [hps], by simp [hps]⟩ hno
            | D => exact absurd ⟨s, by simp [hps], by simp [hps]⟩ hno
          rcases hex with ⟨s0, hneA, hneC⟩
          have hw0 : pairWeight a fzero c fzero (vpair σ s0) = fzero := by
            cases hps : vpair σ s0 with
            | A => exact absurd hps hneA
            | C => exact absurd hps hneC
            | B => rfl
            | D => rfl
          unfold cfgWeight; rw [hv]; simp only [ite_true]; unfold rawWeight
          exact fprod_zero_of_mem (mem_allVertices m m s0) _ hw0
  rw [fsum_subset_zero _ hnd1 (nodup_allEdgeCfgs m m) hsub hzero, fsum_map]

theorem fprod_append {F : Type} [AOF F] {α : Type} (l1 l2 : List α) (f : α → F) :
    fprod (l1 ++ l2) f = fprod l1 f ⊠ fprod l2 f := by
  induction l1 with
  | nil => simp only [List.nil_append, fprod_nil, fone_mul]
  | cons a t ih => simp only [List.cons_append, fprod_cons, ih, fmul_assoc]

theorem fprod_map {F : Type} [AOF F] {α β : Type} (l : List α) (g : α → β) (f : β → F) :
    fprod (l.map g) f = fprod l (fun a => f (g a)) := by
  induction l with
  | nil => rfl
  | cons a t ih => simp only [List.map_cons, fprod_cons, ih]

theorem fprod_perm {F : Type} [AOF F] {α : Type} {l1 l2 : List α} (hp : l1.Perm l2) (f : α → F) :
    fprod l1 f = fprod l2 f := by
  induction hp with
  | nil => rfl
  | cons x _ ih => simp only [fprod_cons, ih]
  | swap x y l =>
    simp only [fprod_cons, ← fmul_assoc, fmul_comm (f y) (f x)]
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- Exact weight of `diagCfg g` on `T_{m,m}`: each diagonal `k ∈ Fin m` contributes `a^m` or `c^m`. -/
theorem cfgWeight_diagCfg {m : Nat} (a c : F) (g : Fin m → Bool) :
    cfgWeight a fzero c fzero (diagCfg g) =
    fprod (allFin m) (fun k => if g k == g (finPred k) then fpow a m else fpow c m) := by
  unfold cfgWeight; rw [diagCfg_valid g]; simp only [ite_true]; unfold rawWeight
  -- Reindex `allVertices m m` via `(x, y) ↦ (diagIdx x y, y)` (bijection on `Fin m × Fin m`)!
  let fwd : Vertex m m → Vertex m m := fun s => (diagIdx s.1 s.2, s.2)
  let bwd : Vertex m m → Vertex m m := fun p =>
    (⟨(p.1.val + p.2.val) % m, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) p.1.isLt)⟩, p.2)
  have hfb : ∀ s : Vertex m m, bwd (fwd s) = s := by
    intro ⟨x, y⟩; apply Prod.ext
    · apply Fin.ext; dsimp only [fwd, bwd, diagIdx]
      have hx := x.isLt; have hy := y.isLt
      rw [Nat.mod_add_mod]
      have h1 : x.val + m - y.val + y.val = x.val + m := by omega
      rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hx]
    · rfl
  have hbf : ∀ p : Vertex m m, fwd (bwd p) = p := by
    intro ⟨k, y⟩; apply Prod.ext
    · apply Fin.ext; dsimp only [fwd, bwd, diagIdx]
      have hk := k.isLt; have hy := y.isLt
      by_cases hlt : k.val + y.val < m
      · rw [Nat.mod_eq_of_lt hlt]
        have h1 : k.val + y.val + m - y.val = k.val + m := by omega
        rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
      · have hmod : (k.val + y.val) % m = k.val + y.val - m := by
          have h1 : k.val + y.val = m + (k.val + y.val - m) := by omega
          calc (k.val + y.val) % m
              = (m + (k.val + y.val - m)) % m := congrArg (· % m) h1
            _ = (k.val + y.val - m) % m := Nat.add_mod_left _ _
            _ = k.val + y.val - m := Nat.mod_eq_of_lt (by omega)
        rw [hmod]
        have h2 : k.val + y.val - m + m - y.val = k.val := by omega
        rw [h2, Nat.mod_eq_of_lt hk]
    · rfl
  have hperm : ((allVertices m m).map fwd).Perm (allVertices m m) := by
    have hnd : ((allVertices m m).map fwd).Nodup :=
      nodup_map_on (nodup_allVertices m m)
        (fun s1 _ s2 _ h => by have := congrArg bwd h; rw [hfb, hfb] at this; exact this)
    exact (List.perm_ext_iff_of_nodup hnd (nodup_allVertices m m)).mpr (fun p =>
      ⟨fun _ => mem_allVertices m m p, fun _ => List.mem_map.mpr ⟨bwd p, mem_allVertices m m _, hbf p⟩⟩)
  let hdiag : Vertex m m → F := fun p => if g p.1 == g (finPred p.1) then a else c
  have hcongr : fprod (allVertices m m) (fun s => pairWeight a fzero c fzero (vpair (diagCfg g) s)) =
      fprod (allVertices m m) (fun s => hdiag (fwd s)) := by
    apply fprod_congr; intro s _
    rw [diagCfg_vpair]
    dsimp only [hdiag, fwd]
    cases (g (diagIdx s.1 s.2) == g (finPred (diagIdx s.1 s.2))) <;> rfl
  rw [hcongr, ← fprod_map, fprod_perm hperm]
  unfold allVertices
  have hfp_lp : ∀ (l1 l2 : List (Fin m)),
      fprod (listProd l1 l2) hdiag = fprod l1 (fun k => fprod l2 (fun y => hdiag (k, y))) := by
    intro l1 l2; induction l1 with
    | nil => rfl
    | cons k tl ih =>
      unfold listProd at ih ⊢
      simp only [List.flatMap_cons, fprod_append, fprod_cons, fprod_map, ih]
  rw [hfp_lp]
  apply fprod_congr; intro k _
  rw [fprod_allFin_const m (fun y => hdiag (k, y)) (if g k == g (finPred k) then a else c) (fun _ => rfl)]
  cases (g k == g (finPred k)) <;> rfl

/-- Counterexample Family 5 (`T_{4,4}`): for `(a, 0, c, 0)` with `a > c > 0`, `covSingle .V < 0`. -/
theorem cov_4x4_diag_AC_neg {a c : F} (hc : fzero ≺ c) (hca : c ≺ a) :
    ∃ C1 C2 : Vertex 4 4 → Bool, covSingle 4 4 a fzero c fzero .V C1 C2 ≺ fzero := by
  let C1 : Vertex 4 4 → Bool := fun s => s.1.val == 0 && s.2.val == 0
  let C2 : Vertex 4 4 → Bool := fun s => (s.1.val == 1 || s.1.val == 2) && s.2.val == 0
  refine ⟨C1, C2, ?_⟩
  rw [covSingle_eq_covPairSet]
  change covPairSet 4 4 a fzero c fzero (fun p => p == .C) C1 C2 ≺ fzero
  unfold covPairSet
  -- Collapse Z, Z1, Z2, Z12 to 16-term sums over `allBoolFuns (allFin 4)`!
  have hZ_col : ZPart 4 4 a fzero c fzero =
      fsum (allBoolFuns (allFin 4)) (fun g => cfgWeight a fzero c fzero (diagCfg g)) := by
    unfold ZPart
    have h1 := fsum_AC_eq_diagSum (m := 4) (by decide) a c (fun _ => true)
    simp only [ite_true] at h1; exact h1
  have hPS_col : ∀ C : Vertex 4 4 → Bool,
      ZPairSet 4 4 a fzero c fzero (fun p => p == .C) C =
      fsum (allBoolFuns (allFin 4)) (fun g =>
        if inPairSetEvent (fun p => p == .C) C (diagCfg g) then cfgWeight a fzero c fzero (diagCfg g) else fzero) := by
    intro C; unfold ZPairSet
    exact fsum_AC_eq_diagSum (m := 4) (by decide) a c (inPairSetEvent (fun p => p == .C) C)
  let i0 : Fin 4 := ⟨0, by decide⟩; let i1 : Fin 4 := ⟨1, by decide⟩
  let i2 : Fin 4 := ⟨2, by decide⟩; let i3 : Fin 4 := ⟨3, by decide⟩
  have hd00 : diagIdx i0 i0 = i0 := by decide
  have hd10 : diagIdx i1 i0 = i1 := by decide
  have hd20 : diagIdx i2 i0 = i2 := by decide
  have hp0 : finPred i0 = i3 := by decide
  have hp1 : finPred i1 = i0 := by decide
  have hp2 : finPred i2 = i1 := by decide
  have haf4 : allFin 4 = [i0, i1, i2, i3] := rfl
  have hev1 : ∀ g : Fin 4 → Bool,
      inPairSetEvent (fun p => p == .C) C1 (diagCfg g) = (g i0 != g i3) := by
    intro g; unfold inPairSetEvent
    have h0 : vpair (diagCfg g) (i0, i0) = if g i0 == g i3 then .A else .C := by
      rw [diagCfg_vpair, hd00, hp0]
    have hall : (allVertices 4 4).all (fun s => !C1 s || (vpair (diagCfg g) s == .C)) =
                (vpair (diagCfg g) (i0, i0) == .C) := by
      unfold allVertices; rw [haf4]; simp [listProd, C1, i0, i1, i2, i3]
    rw [hall, h0]; cases g i0 <;> cases g i3 <;> rfl
  have hev2 : ∀ g : Fin 4 → Bool,
      inPairSetEvent (fun p => p == .C) C2 (diagCfg g) = ((g i1 != g i0) && (g i2 != g i1)) := by
    intro g; unfold inPairSetEvent
    have h1 : vpair (diagCfg g) (i1, i0) = if g i1 == g i0 then .A else .C := by
      rw [diagCfg_vpair, hd10, hp1]
    have h2 : vpair (diagCfg g) (i2, i0) = if g i2 == g i1 then .A else .C := by
      rw [diagCfg_vpair, hd20, hp2]
    have h16 : allVertices 4 4 =
        [(i0,i0),(i0,i1),(i0,i2),(i0,i3),(i1,i0),(i1,i1),(i1,i2),(i1,i3),
         (i2,i0),(i2,i1),(i2,i2),(i2,i3),(i3,i0),(i3,i1),(i3,i2),(i3,i3)] := by decide
    have hall : (allVertices 4 4).all (fun s => !C2 s || (vpair (diagCfg g) s == .C)) =
                ((vpair (diagCfg g) (i1, i0) == .C) && (vpair (diagCfg g) (i2, i0) == .C)) := by
      rw [h16]
      change (true && (true && (true && (true &&
             ((vpair (diagCfg g) (i1, i0) == .C) && (true && (true && (true &&
             ((vpair (diagCfg g) (i2, i0) == .C) && (true && (true && (true &&
             (true && (true && (true && (true && true)))))))))))))))) = _
      simp only [Bool.true_and, Bool.and_true]
    rw [hall, h1, h2]; cases g i0 <;> cases g i1 <;> cases g i2 <;> rfl
  have hev12 : ∀ g : Fin 4 → Bool,
      inPairSetEvent (fun p => p == .C) (unionSet C1 C2) (diagCfg g) =
      ((g i0 != g i3) && (g i1 != g i0) && (g i2 != g i1)) := by
    intro g; unfold inPairSetEvent
    have h0 : vpair (diagCfg g) (i0, i0) = if g i0 == g i3 then .A else .C := by
      rw [diagCfg_vpair, hd00, hp0]
    have h1 : vpair (diagCfg g) (i1, i0) = if g i1 == g i0 then .A else .C := by
      rw [diagCfg_vpair, hd10, hp1]
    have h2 : vpair (diagCfg g) (i2, i0) = if g i2 == g i1 then .A else .C := by
      rw [diagCfg_vpair, hd20, hp2]
    have h16 : allVertices 4 4 =
        [(i0,i0),(i0,i1),(i0,i2),(i0,i3),(i1,i0),(i1,i1),(i1,i2),(i1,i3),
         (i2,i0),(i2,i1),(i2,i2),(i2,i3),(i3,i0),(i3,i1),(i3,i2),(i3,i3)] := by decide
    have hall : (allVertices 4 4).all (fun s => !unionSet C1 C2 s || (vpair (diagCfg g) s == .C)) =
                ((vpair (diagCfg g) (i0, i0) == .C) && ((vpair (diagCfg g) (i1, i0) == .C) && (vpair (diagCfg g) (i2, i0) == .C))) := by
      rw [h16]
      change ((vpair (diagCfg g) (i0, i0) == .C) && (true && (true && (true &&
             ((vpair (diagCfg g) (i1, i0) == .C) && (true && (true && (true &&
             ((vpair (diagCfg g) (i2, i0) == .C) && (true && (true && (true &&
             (true && (true && (true && (true && true)))))))))))))))) = _
      simp only [Bool.true_and, Bool.and_true]
    rw [hall, h0, h1, h2]; cases g i0 <;> cases g i1 <;> cases g i2 <;> cases g i3 <;> rfl
  let A4 := fpow a 4
  let C4 := fpow c 4
  have hsum16 : ∀ h : Bool → Bool → Bool → Bool → F,
      fsum (allBoolFuns (allFin 4)) (fun g => h (g i0) (g i1) (g i2) (g i3)) =
      (((h false false false false ⊞ h false false false true) ⊞ (h false false true false ⊞ h false false true true)) ⊞
       ((h false true false false ⊞ h false true false true) ⊞ (h false true true false ⊞ h false true true true))) ⊞
      (((h true false false false ⊞ h true false false true) ⊞ (h true false true false ⊞ h true false true true)) ⊞
       ((h true true false false ⊞ h true true false true) ⊞ (h true true true false ⊞ h true true true true))) := by
    intro h
    have haf4 : allFin 4 = [i0, i1, i2, i3] := rfl
    rw [haf4]
    simp only [allBoolFuns, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               fsum_cons, fsum_nil, fadd_zero, i0, i1, i2, i3,
               Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false]
    simp only [fadd_assoc]
  have hw_diag : ∀ g : Fin 4 → Bool,
      cfgWeight a fzero c fzero (diagCfg g) =
      (if g i0 == g i3 then A4 else C4) ⊠ ((if g i1 == g i0 then A4 else C4) ⊠
      ((if g i2 == g i1 then A4 else C4) ⊠ (if g i3 == g i2 then A4 else C4))) := by
    intro g; rw [cfgWeight_diagCfg]
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, fmul_one]
    rfl
  let A2 := A4 ⊠ A4; let C2' := C4 ⊠ C4
  let AA := A2 ⊠ A2; let AC := A2 ⊠ C2'; let CC := C2' ⊠ C2'
  have h2x : ∀ t : F, t ⊞ t = (fone ⊞ fone) ⊠ t := fun t => by rw [fright_distrib, fone_mul]
  have m_aaaa : A4 ⊠ (A4 ⊠ (A4 ⊠ A4)) = AA := by unfold AA A2; rw [fmul_assoc A4 A4 (A4 ⊠ A4)]
  have m_cccc : C4 ⊠ (C4 ⊠ (C4 ⊠ C4)) = CC := by unfold CC C2'; rw [fmul_assoc C4 C4 (C4 ⊠ C4)]
  have m_aacc : A4 ⊠ (A4 ⊠ (C4 ⊠ C4)) = AC := by unfold AC A2 C2'; rw [fmul_assoc A4 A4 (C4 ⊠ C4)]
  have m_ccaa : C4 ⊠ (C4 ⊠ (A4 ⊠ A4)) = AC := by
    unfold AC A2 C2'; rw [← fmul_assoc C4 C4 (A4 ⊠ A4), fmul_comm (C4 ⊠ C4) (A4 ⊠ A4)]
  have m_acca : A4 ⊠ (C4 ⊠ (C4 ⊠ A4)) = AC := by
    rw [← m_aacc]
    apply congrArg (fun z => A4 ⊠ z)
    rw [fmul_comm C4 A4, ← fmul_assoc C4 A4 C4, fmul_comm C4 A4, fmul_assoc A4 C4 C4]
  have m_caac : C4 ⊠ (A4 ⊠ (A4 ⊠ C4)) = AC := by
    rw [← m_ccaa]
    apply congrArg (fun z => C4 ⊠ z)
    rw [fmul_comm A4 C4, ← fmul_assoc A4 C4 A4, fmul_comm A4 C4, fmul_assoc C4 A4 A4]
  have m_acac : A4 ⊠ (C4 ⊠ (A4 ⊠ C4)) = AC := by
    rw [← m_aacc]
    apply congrArg (fun z => A4 ⊠ z)
    rw [← fmul_assoc C4 A4 C4, fmul_comm C4 A4, fmul_assoc A4 C4 C4]
  have m_caca : C4 ⊠ (A4 ⊠ (C4 ⊠ A4)) = AC := by
    rw [← m_ccaa]
    apply congrArg (fun z => C4 ⊠ z)
    rw [← fmul_assoc A4 C4 A4, fmul_comm A4 C4, fmul_assoc C4 A4 A4]
  have hft : (false == true) = false := rfl
  have htf : (true == false) = false := rfl
  let c2 : F := fone ⊞ fone
  let c6 : F := c2 ⊞ c2 ⊞ c2
  have hZ : ZPart 4 4 a fzero c fzero = c2 ⊠ ((AA ⊞ CC) ⊞ c6 ⊠ AC) := by
    rw [hZ_col, fsum_congr (fun g _ => hw_diag g)]
    rw [hsum16 (fun b0 b1 b2 b3 => (if b0 == b3 then A4 else C4) ⊠ ((if b1 == b0 then A4 else C4) ⊠ ((if b2 == b1 then A4 else C4) ⊠ (if b3 == b2 then A4 else C4))))]
    simp only [beq_self_eq_true, hft, htf, Bool.false_eq_true, ite_true, ite_false,
               m_aaaa, m_cccc, m_aacc, m_ccaa, m_acca, m_caac, m_acac, m_caca]
    have hhalf : (((AA ⊞ AC) ⊞ (AC ⊞ AC)) ⊞ ((AC ⊞ CC) ⊞ (AC ⊞ AC))) = (AA ⊞ CC) ⊞ c6 ⊠ AC := by
      have h6 : c6 ⊠ AC = (AC ⊞ AC) ⊞ ((AC ⊞ AC) ⊞ (AC ⊞ AC)) := by
        unfold c6 c2; simp only [fright_distrib, fone_mul, fadd_assoc]
      rw [h6]
      rw [fadd_assoc AA AC (AC ⊞ AC),
          fadd_assoc AA (AC ⊞ (AC ⊞ AC)) ((AC ⊞ CC) ⊞ (AC ⊞ AC)),
          fadd_comm (AC ⊞ (AC ⊞ AC)) ((AC ⊞ CC) ⊞ (AC ⊞ AC)),
          fadd_assoc (AC ⊞ CC) (AC ⊞ AC) (AC ⊞ (AC ⊞ AC)),
          fadd_comm AC CC,
          fadd_assoc CC AC ((AC ⊞ AC) ⊞ (AC ⊞ (AC ⊞ AC))),
          ← fadd_assoc AA CC]
      apply congrArg (fun z => (AA ⊞ CC) ⊞ z)
      rw [fadd_comm AC ((AC ⊞ AC) ⊞ (AC ⊞ (AC ⊞ AC))),
          fadd_assoc (AC ⊞ AC) (AC ⊞ (AC ⊞ AC)) AC,
          fadd_comm (AC ⊞ (AC ⊞ AC)) AC,
          ← fadd_assoc AC AC (AC ⊞ AC)]
    have hhalf2 : (((AC ⊞ AC) ⊞ (CC ⊞ AC)) ⊞ ((AC ⊞ AC) ⊞ (AC ⊞ AA))) = (AA ⊞ CC) ⊞ c6 ⊠ AC := by
      have h1 : (AC ⊞ AC) ⊞ (CC ⊞ AC) = (AC ⊞ CC) ⊞ (AC ⊞ AC) := by
        rw [fadd_comm (AC ⊞ AC), fadd_comm CC AC]
      have h2 : (AC ⊞ AC) ⊞ (AC ⊞ AA) = (AA ⊞ AC) ⊞ (AC ⊞ AC) := by
        rw [fadd_comm (AC ⊞ AC), fadd_comm AC AA]
      rw [h1, h2, fadd_comm]; exact hhalf
    rw [hhalf, hhalf2, h2x]
  have hZ1 : ZPairSet 4 4 a fzero c fzero (fun p => p == .C) C1 = c2 ⊠ (CC ⊞ (c2 ⊞ fone) ⊠ AC) := by
    rw [hPS_col C1, fsum_congr (fun g _ => by rw [hev1 g, hw_diag g])]
    rw [hsum16 (fun b0 b1 b2 b3 => if (b0 != b3) then (if b0 == b3 then A4 else C4) ⊠ ((if b1 == b0 then A4 else C4) ⊠ ((if b2 == b1 then A4 else C4) ⊠ (if b3 == b2 then A4 else C4))) else fzero)]
    simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
               beq_self_eq_true, hft, htf, Bool.false_eq_true,
               ite_true, ite_false, fzero_add, fadd_zero,
               m_aaaa, m_cccc, m_aacc, m_ccaa, m_acca, m_caac, m_acac, m_caca]
    have h3 : (c2 ⊞ fone) ⊠ AC = AC ⊞ (AC ⊞ AC) := by
      unfold c2; simp only [fright_distrib, fone_mul, fadd_assoc]
    have hl : (AC ⊞ AC) ⊞ (CC ⊞ AC) = CC ⊞ (c2 ⊞ fone) ⊠ AC := by
      rw [h3, fadd_comm (AC ⊞ AC) (CC ⊞ AC), fadd_assoc CC AC (AC ⊞ AC)]
    have hr : (AC ⊞ CC) ⊞ (AC ⊞ AC) = CC ⊞ (c2 ⊞ fone) ⊠ AC := by
      rw [h3, fadd_comm AC CC, fadd_assoc CC AC (AC ⊞ AC)]
    rw [hl, hr, h2x]
  have hZ2 : ZPairSet 4 4 a fzero c fzero (fun p => p == .C) C2 = c2 ⊠ (CC ⊞ AC) := by
    rw [hPS_col C2, fsum_congr (fun g _ => by rw [hev2 g, hw_diag g])]
    rw [hsum16 (fun b0 b1 b2 b3 => if ((b1 != b0) && (b2 != b1)) then (if b0 == b3 then A4 else C4) ⊠ ((if b1 == b0 then A4 else C4) ⊠ ((if b2 == b1 then A4 else C4) ⊠ (if b3 == b2 then A4 else C4))) else fzero)]
    simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
               Bool.false_and, Bool.true_and, beq_self_eq_true, hft, htf,
               Bool.false_eq_true, ite_true, ite_false, fzero_add, fadd_zero,
               m_aaaa, m_cccc, m_aacc, m_ccaa, m_acca, m_caac, m_acac, m_caca]
    rw [fadd_comm AC CC, h2x]
  have hZ12 : ZPairSet 4 4 a fzero c fzero (fun p => p == .C) (unionSet C1 C2) = c2 ⊠ CC := by
    rw [hPS_col (unionSet C1 C2), fsum_congr (fun g _ => by rw [hev12 g, hw_diag g])]
    rw [hsum16 (fun b0 b1 b2 b3 => if ((b0 != b3) && (b1 != b0) && (b2 != b1)) then (if b0 == b3 then A4 else C4) ⊠ ((if b1 == b0 then A4 else C4) ⊠ ((if b2 == b1 then A4 else C4) ⊠ (if b3 == b2 then A4 else C4))) else fzero)]
    simp only [bne_self_eq_false, Bool.bne_true, Bool.bne_false, Bool.not_false,
               Bool.false_and, Bool.true_and, beq_self_eq_true, hft, htf,
               Bool.false_eq_true, ite_true, ite_false, fzero_add, fadd_zero,
               m_aaaa, m_cccc, m_aacc, m_ccaa, m_acca, m_caac, m_acac, m_caca]
    rw [h2x]
  rw [hZ, hZ1, hZ2, hZ12]
  have hAACC : AA ⊠ CC = AC ⊠ AC := by
    unfold AA CC AC
    rw [fmul_assoc A2 A2 (C2' ⊠ C2'), ← fmul_assoc A2 C2' C2', fmul_comm A2 C2',
        fmul_assoc C2' A2 C2', ← fmul_assoc A2 C2' (A2 ⊠ C2'), fmul_comm C2' A2]
  have hinner : ((AA ⊞ CC) ⊞ c6 ⊠ AC) ⊠ CC ⊟ (CC ⊞ (c2 ⊞ fone) ⊠ AC) ⊠ (CC ⊞ AC) =
      fneg (c2 ⊠ (AC ⊠ (AC ⊟ CC))) := by
    have hsum_eq : ((AA ⊞ CC) ⊞ c6 ⊠ AC) ⊠ CC ⊞ c2 ⊠ (AC ⊠ (AC ⊟ CC)) =
        (CC ⊞ (c2 ⊞ fone) ⊠ AC) ⊠ (CC ⊞ AC) := by
      have h3eq : (c2 ⊞ fone) ⊠ AC = c2 ⊠ AC ⊞ AC := by rw [fright_distrib, fone_mul]
      simp only [fleft_distrib, fright_distrib, fmul_sub, fone_mul, hAACC]
      have h6m2 : c6 ⊠ AC ⊠ CC ⊟ c2 ⊠ (AC ⊠ CC) = (c2 ⊞ c2) ⊠ (AC ⊠ CC) := by
        unfold c6
        rw [fright_distrib (c2 ⊞ c2) c2 AC, fright_distrib ((c2 ⊞ c2) ⊠ AC) (c2 ⊠ AC) CC,
            fmul_assoc (c2 ⊞ c2) AC CC, fmul_assoc c2 AC CC]
        unfold fsub; rw [fadd_assoc, fadd_right_neg, fadd_zero]
      have h1p2 : AC ⊠ AC ⊞ c2 ⊠ (AC ⊠ AC) = (c2 ⊞ fone) ⊠ (AC ⊠ AC) := by
        rw [fright_distrib c2 fone (AC ⊠ AC), fone_mul, fadd_comm]
      have h3p1 : (c2 ⊞ fone) ⊠ AC ⊠ CC ⊞ CC ⊠ AC = (c2 ⊞ c2) ⊠ (AC ⊠ CC) := by
        rw [fmul_comm CC AC, fmul_assoc (c2 ⊞ fone) AC CC]
        have h : (c2 ⊞ fone) ⊠ (AC ⊠ CC) ⊞ fone ⊠ (AC ⊠ CC) = ((c2 ⊞ fone) ⊞ fone) ⊠ (AC ⊠ CC) :=
          (fright_distrib _ _ _).symm
        rw [fone_mul] at h; rw [h]; unfold c2; rw [fadd_assoc]
      have hLHS : (AC ⊠ AC ⊞ CC ⊠ CC ⊞ c6 ⊠ AC ⊠ CC) ⊞ (c2 ⊠ (AC ⊠ AC) ⊟ c2 ⊠ (AC ⊠ CC)) =
          CC ⊠ CC ⊞ ((c2 ⊞ c2) ⊠ (AC ⊠ CC) ⊞ (c2 ⊞ fone) ⊠ (AC ⊠ AC)) := by
        rw [← h6m2, ← h1p2]
        generalize c2 ⊠ (AC ⊠ AC) = S; generalize c2 ⊠ (AC ⊠ CC) = T
        generalize AC ⊠ AC = P; generalize CC ⊠ CC = Q; generalize c6 ⊠ AC ⊠ CC = R
        unfold fsub
        rw [fadd_comm P Q, fadd_assoc Q P R, fadd_assoc Q (P ⊞ R) (S ⊞ fneg T)]
        apply congrArg (fun z => Q ⊞ z)
        rw [fadd_assoc P R (S ⊞ fneg T), fadd_comm R (S ⊞ fneg T),
            fadd_assoc S (fneg T) R, fadd_comm (fneg T) R,
            ← fadd_assoc P S (R ⊞ fneg T), fadd_comm (P ⊞ S) (R ⊞ fneg T)]
      have hRHS : (CC ⊠ CC ⊞ (c2 ⊞ fone) ⊠ AC ⊠ CC) ⊞ (CC ⊠ AC ⊞ (c2 ⊞ fone) ⊠ AC ⊠ AC) =
          CC ⊠ CC ⊞ ((c2 ⊞ c2) ⊠ (AC ⊠ CC) ⊞ (c2 ⊞ fone) ⊠ (AC ⊠ AC)) := by
        rw [fadd_assoc (CC ⊠ CC), ← fadd_assoc ((c2 ⊞ fone) ⊠ AC ⊠ CC) (CC ⊠ AC), h3p1,
            fmul_assoc (c2 ⊞ fone) AC AC]
      have hrhs_r : (CC ⊠ CC ⊞ (c2 ⊠ AC ⊠ CC ⊞ AC ⊠ CC)) ⊞ (CC ⊠ AC ⊞ (c2 ⊠ AC ⊠ AC ⊞ AC ⊠ AC)) =
          (CC ⊠ CC ⊞ (c2 ⊞ fone) ⊠ AC ⊠ CC) ⊞ (CC ⊠ AC ⊞ (c2 ⊞ fone) ⊠ AC ⊠ AC) := by
        rw [← fright_distrib (c2 ⊠ AC) AC CC, ← fright_distrib (c2 ⊠ AC) AC AC, ← h3eq]
      rw [hLHS, hrhs_r, hRHS]
    have hneg_id : ∀ A B C : F, A ⊞ B = C → A ⊟ C = fneg B := fun A B C h => by
      subst h; unfold fsub; rw [fneg_add, ← fadd_assoc, fadd_right_neg, fzero_add]
    exact hneg_id _ _ _ hsum_eq
  -- Factor out c2 * c2 = 4 > 0!
  have hfac : (c2 ⊠ ((AA ⊞ CC) ⊞ c6 ⊠ AC)) ⊠ (c2 ⊠ CC) ⊟
      (c2 ⊠ (CC ⊞ (c2 ⊞ fone) ⊠ AC)) ⊠ (c2 ⊠ (CC ⊞ AC)) =
      (c2 ⊠ c2) ⊠ (((AA ⊞ CC) ⊞ c6 ⊠ AC) ⊠ CC ⊟ (CC ⊞ (c2 ⊞ fone) ⊠ AC) ⊠ (CC ⊞ AC)) := by
    have hpull : ∀ X Y : F, (c2 ⊠ X) ⊠ (c2 ⊠ Y) = (c2 ⊠ c2) ⊠ (X ⊠ Y) := fun X Y => by
      rw [fmul_assoc c2 X (c2 ⊠ Y), ← fmul_assoc X c2 Y, fmul_comm X c2, fmul_assoc c2 X Y, ← fmul_assoc]
    rw [hpull, hpull, ← fmul_sub]
  rw [hfac, hinner, fmul_neg]
  -- Prove 4 * 2 * AC * (AC - CC) > 0 since a > c > 0!
  have ha : fzero ≺ a := flt_trans hc hca
  have hA4_pos : fzero ≺ A4 := fpow_pos ha 4
  have hC4_pos : fzero ≺ C4 := fpow_pos hc 4
  have hC4_lt_A4 : C4 ≺ A4 := by
    unfold C4 A4
    have hpow_lt : ∀ k : Nat, 0 < k → fpow c k ≺ fpow a k := by
      intro k hk; induction k with
      | zero => omega
      | succ k ih =>
        cases k with
        | zero => simp only [fpow, fone_mul]; exact hca
        | succ k' =>
          simp only [fpow]
          exact flt_of_le_of_lt
            (fmul_le_mul_of_nonneg_right (fle_of_lt (ih (by omega))) (fle_of_lt hc))
            (fmul_lt_mul_of_pos_left hca (fpow_pos ha (k' + 1)))
    exact hpow_lt 4 (by decide)
  have hC2_lt_A2 : C2' ≺ A2 :=
    flt_of_le_of_lt (fmul_le_mul_of_nonneg_right (fle_of_lt hC4_lt_A4) (fle_of_lt hC4_pos))
                    (fmul_lt_mul_of_pos_left hC4_lt_A4 hA4_pos)
  have hC2_pos : fzero ≺ C2' := fmul_pos hC4_pos hC4_pos
  have hA2_pos : fzero ≺ A2 := fmul_pos hA4_pos hA4_pos
  have hAC_pos : fzero ≺ AC := fmul_pos hA2_pos hC2_pos
  have hACmCC_pos : fzero ≺ AC ⊟ CC := by
    unfold AC CC; rw [← fsub_mul]; exact fmul_pos (fsub_pos.mpr hC2_lt_A2) hC2_pos
  have hpos : fzero ≺ (c2 ⊠ c2) ⊠ (c2 ⊠ (AC ⊠ (AC ⊟ CC))) :=
    fmul_pos (fmul_pos ftwo_pos ftwo_pos) (fmul_pos ftwo_pos (fmul_pos hAC_pos hACmCC_pos))
  have hlt := fadd_lt_add_left (fneg ((c2 ⊠ c2) ⊠ (c2 ⊠ (AC ⊠ (AC ⊟ CC))))) hpos
  rw [fadd_zero, fadd_left_neg] at hlt; exact hlt

/-! ### Odd-Torus Theorems on `T_{3,3}`: Diagonal Equal-Weight Failure & Uniform-Model Erratum -/

/-- On `T_{3,3}`, the equal two-weight ray `(t, 0, t, 0)` (`t > 0`) fails GKS even on a
    contractible 3-vertex path `C1 = {(0,0)}`, `C2 = {(1,0),(1,2)}` (exact covariance `-8 t^18 < 0`). -/
theorem cov_3x3_diag_equal_neg {t : F} (ht : fzero ≺ t) :
    let C1 : Vertex 3 3 → Bool := fun s => s.1.val == 0 && s.2.val == 0
    let C2 : Vertex 3 3 → Bool := fun s => s.1.val == 1 && (s.2.val == 0 || s.2.val == 2)
    covSingle 3 3 t fzero t fzero .V C1 C2 ≺ fzero := by
  intro C1 C2
  rw [covSingle_eq_covPairSet]
  change covPairSet 3 3 t fzero t fzero (fun p => p == .C) C1 C2 ≺ fzero
  unfold covPairSet
  have hZ_col : ZPart 3 3 t fzero t fzero =
      fsum (allBoolFuns (allFin 3)) (fun g => cfgWeight t fzero t fzero (diagCfg g)) := by
    unfold ZPart
    have h1 := fsum_AC_eq_diagSum (m := 3) (by decide) t t (fun _ => true)
    simp only [ite_true] at h1; exact h1
  have hPS_col : ∀ C : Vertex 3 3 → Bool,
      ZPairSet 3 3 t fzero t fzero (fun p => p == .C) C =
      fsum (allBoolFuns (allFin 3)) (fun g =>
        if inPairSetEvent (fun p => p == .C) C (diagCfg g) then cfgWeight t fzero t fzero (diagCfg g) else fzero) := by
    intro C; unfold ZPairSet
    exact fsum_AC_eq_diagSum (m := 3) (by decide) t t (inPairSetEvent (fun p => p == .C) C)
  let i0 : Fin 3 := ⟨0, by decide⟩; let i1 : Fin 3 := ⟨1, by decide⟩; let i2 : Fin 3 := ⟨2, by decide⟩
  have hd00 : diagIdx i0 i0 = i0 := by decide
  have hd10 : diagIdx i1 i0 = i1 := by decide
  have hd12 : diagIdx i1 i2 = i2 := by decide
  have hp0 : finPred i0 = i2 := by decide
  have hp1 : finPred i1 = i0 := by decide
  have hp2 : finPred i2 = i1 := by decide
  let W : F := fpow t 3 ⊠ (fpow t 3 ⊠ fpow t 3)
  have hw_const : ∀ g : Fin 3 → Bool, cfgWeight t fzero t fzero (diagCfg g) = W := by
    intro g; rw [cfgWeight_diagCfg]
    simp only [allFin, List.map_cons, List.map_nil, fprod_cons, fprod_nil, fmul_one, ite_self]; rfl
  have hev1 : ∀ g : Fin 3 → Bool,
      inPairSetEvent (fun p => p == .C) C1 (diagCfg g) = (g i0 != g i2) := by
    intro g; unfold inPairSetEvent
    have h0 : vpair (diagCfg g) (i0, i0) = if g i0 == g i2 then .A else .C := by
      rw [diagCfg_vpair, hd00, hp0]
    have hall : (allVertices 3 3).all (fun s => !C1 s || (vpair (diagCfg g) s == .C)) =
                (vpair (diagCfg g) (i0, i0) == .C) := by
      simp [allVertices, listProd, allFin, C1, i0]
    rw [hall, h0]; cases g i0 <;> cases g i2 <;> rfl
  have hev2 : ∀ g : Fin 3 → Bool,
      inPairSetEvent (fun p => p == .C) C2 (diagCfg g) = ((g i1 != g i0) && (g i2 != g i1)) := by
    intro g; unfold inPairSetEvent
    have h1 : vpair (diagCfg g) (i1, i0) = if g i1 == g i0 then .A else .C := by
      rw [diagCfg_vpair, hd10, hp1]
    have h2 : vpair (diagCfg g) (i1, i2) = if g i2 == g i1 then .A else .C := by
      rw [diagCfg_vpair, hd12, hp2]
    have hall : (allVertices 3 3).all (fun s => !C2 s || (vpair (diagCfg g) s == .C)) =
                ((vpair (diagCfg g) (i1, i0) == .C) && (vpair (diagCfg g) (i1, i2) == .C)) := by
      simp [allVertices, listProd, allFin, C2, i0, i1, i2]
    rw [hall, h1, h2]; cases g i0 <;> cases g i1 <;> cases g i2 <;> rfl
  have hev12 : ∀ g : Fin 3 → Bool,
      inPairSetEvent (fun p => p == .C) (unionSet C1 C2) (diagCfg g) = false := by
    intro g; unfold inPairSetEvent
    have h0 : vpair (diagCfg g) (i0, i0) = if g i0 == g i2 then .A else .C := by
      rw [diagCfg_vpair, hd00, hp0]
    have h1 : vpair (diagCfg g) (i1, i0) = if g i1 == g i0 then .A else .C := by
      rw [diagCfg_vpair, hd10, hp1]
    have h2 : vpair (diagCfg g) (i1, i2) = if g i2 == g i1 then .A else .C := by
      rw [diagCfg_vpair, hd12, hp2]
    have hall : (allVertices 3 3).all (fun s => !unionSet C1 C2 s || (vpair (diagCfg g) s == .C)) =
                ((vpair (diagCfg g) (i0, i0) == .C) && ((vpair (diagCfg g) (i1, i0) == .C) && (vpair (diagCfg g) (i1, i2) == .C))) := by
      simp [allVertices, listProd, allFin, C1, C2, unionSet, i0, i1, i2]
    rw [hall, h0, h1, h2]; cases g i0 <;> cases g i1 <;> cases g i2 <;> rfl
  have hsum8 : ∀ h : Bool → Bool → Bool → F,
      fsum (allBoolFuns (allFin 3)) (fun g => h (g i0) (g i1) (g i2)) =
      ((h false false false ⊞ h false false true) ⊞ (h false true false ⊞ h false true true)) ⊞
      ((h true false false ⊞ h true false true) ⊞ (h true true false ⊞ h true true true)) := by
    intro h
    have haf3 : allFin 3 = [i0, i1, i2] := rfl
    rw [haf3]
    simp only [allBoolFuns, List.map_cons, List.map_nil, List.cons_append, List.nil_append,
               fsum_cons, fsum_nil, fadd_zero, i0, i1, i2,
               Fin.mk.injEq, Nat.reduceEqDiff, ite_true, ite_false]
    simp only [fadd_assoc]
  have hZ12 : ZPairSet 3 3 t fzero t fzero (fun p => p == .C) (unionSet C1 C2) = fzero := by
    have hz : ∀ g ∈ allBoolFuns (allFin 3),
        (if inPairSetEvent (fun p => p == .C) (unionSet C1 C2) (diagCfg g) then cfgWeight t fzero t fzero (diagCfg g) else fzero) = fzero := by
      intro g _; rw [hev12 g]; rfl
    rw [hPS_col (unionSet C1 C2), fsum_congr hz, fsum_zero]
  have hZ1 : ZPairSet 3 3 t fzero t fzero (fun p => p == .C) C1 = (W ⊞ W) ⊞ (W ⊞ W) := by
    rw [hPS_col C1, fsum_congr (fun g _ => by rw [hev1 g, hw_const g])]
    rw [hsum8 (fun b0 _ b2 => if (b0 != b2) then W else fzero)]
    simp [fzero_add, fadd_zero]
  have hZ2 : ZPairSet 3 3 t fzero t fzero (fun p => p == .C) C2 = W ⊞ W := by
    rw [hPS_col C2, fsum_congr (fun g _ => by rw [hev2 g, hw_const g])]
    rw [hsum8 (fun b0 b1 b2 => if ((b1 != b0) && (b2 != b1)) then W else fzero)]
    simp [fzero_add, fadd_zero]
  rw [hZ12, hZ1, hZ2, fmul_zero, fzero_sub]
  have hW_pos : fzero ≺ W := fmul_pos (fpow_pos ht 3) (fmul_pos (fpow_pos ht 3) (fpow_pos ht 3))
  have hprod_pos : fzero ≺ ((W ⊞ W) ⊞ (W ⊞ W)) ⊠ (W ⊞ W) :=
    fmul_pos (fadd_pos (fadd_pos hW_pos hW_pos) (fadd_pos hW_pos hW_pos)) (fadd_pos hW_pos hW_pos)
  have hlt := fadd_lt_add_left (fneg (((W ⊞ W) ⊞ (W ⊞ W)) ⊠ (W ⊞ W))) hprod_pos
  rw [fadd_zero, fadd_left_neg] at hlt; exact hlt

/-- **Erratum in Björnberg–Lees Theorem 1.1 on odd tori (even at the uniform point `a=b=c=d=t>0`)**:
    On the simple odd torus `T_{3,3}`, let `C1 = {(0,0),(0,1),(1,0),(1,1)}` and `C2 = {(2,2)}`.
    Then `C1 ∪ C2` is strictly contractible (a `2×2` square plus an isolated vertex `(2,2)` whose
    four neighbors are all outside `C1 ∪ C2`), yet `covSingle 3 3 t t t t .VII C1 C2 < 0`! -/
theorem erratum_3x3_uniform_neg {t : F} (ht : fzero ≺ t) :
    let C1 : Vertex 3 3 → Bool := fun s => s.1.val < 2 && s.2.val < 2
    let C2 : Vertex 3 3 → Bool := fun s => s.1.val == 2 && s.2.val == 2
    -- (1) `(2,2)` has NO neighbor in `C1 ∪ C2`, and every vertex of `C1` lies in `[0,1]×[0,1]`:
    (∀ s : Vertex 3 3, unionSet C1 C2 s = true →
      (s.1.val < 2 ∧ s.2.val < 2) ∨ (s.1.val = 2 ∧ s.2.val = 2)) ∧
    -- (2) Yet the uniform single-type GKS inequality for `η = VII` STRICTLY FAILS:
    covSingle 3 3 t t t t .VII C1 C2 ≺ fzero := by
  intro C1 C2
  constructor
  · intro ⟨x, y⟩ hs
    simp only [unionSet, C1, C2, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hs
    exact hs
  · -- Use our exact uniform characterization `uniform_exact_iff_arbitrary_torus`!
    -- Show `¬ (fzero ≼ covSingle ...)`, then conclude `covSingle ... ≺ fzero` by totality!
    cases flt_or_ge (covSingle 3 3 t t t t .VII C1 C2) fzero with
    | inl hlt => exact hlt
    | inr hge =>
      exfalso
      have hiff := (uniform_exact_iff_arbitrary_torus 3 3 ht .VII C1 C2).mp hge
      -- Witness 1: valid config in `A^.VII_{C1}`
      let σ1 : EdgeCfg 3 3 := fun e =>
        match e.1, e.2.1.val, e.2.2.val with
        | false, 0, 0 => true | false, 2, 1 => true | false, 1, 1 => true
        | true,  0, 0 => true | true,  1, 2 => true | true,  1, 1 => true
        | _, _, _ => false
      have hσ1_valid : isValid8vx σ1 = true := by decide
      have hσ1_ev : inSingleEvent .VII C1 σ1 = true := by decide
      -- Witness 2: valid 4-edge plaquette config in `A^.VII_{C2}`
      let σ2 : EdgeCfg 3 3 := fun e =>
        match e.1, e.2.1.val, e.2.2.val with
        | false, 2, 2 => true | true, 2, 2 => true
        | false, 2, 0 => true | true, 0, 2 => true
        | _, _, _ => false
      have hσ2_valid : isValid8vx σ2 = true := by decide
      have hσ2_ev : inSingleEvent .VII C2 σ2 = true := by decide
      rcases hiff with hno1 | hno2 | ⟨σ, hvalid, hev⟩
      · have h := hno1 σ1 hσ1_valid; rw [hσ1_ev] at h; cases h
      · have h := hno2 σ2 hσ2_valid; rw [hσ2_ev] at h; cases h
      · -- 5-vertex parity contradiction!
        -- At any valid vertex s, define χ1(s) = σ(E) ^^ σ(W) = σ(N) ^^ σ(S).
        have hvalid_at : ∀ s : Vertex 3 3,
            xor (σ (edgeEast s)) (σ (edgeWest s)) = xor (σ (edgeNorth s)) (σ (edgeSouth s)) := by
          intro s
          have hv := (List.all_eq_true.mp hvalid) s (mem_allVertices 3 3 s)
          unfold vertexValid at hv
          generalize σ (edgeEast s) = e1 at hv ⊢
          generalize σ (edgeNorth s) = e2 at hv ⊢
          generalize σ (edgeWest s) = e3 at hv ⊢
          generalize σ (edgeSouth s) = e4 at hv ⊢
          cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> simp_all
        have hpairD_chi : ∀ s : Vertex 3 3, unionSet C1 C2 s = true →
            xor (σ (edgeEast s)) (σ (edgeWest s)) = true := by
          intro s hs
          have hev_s := (List.all_eq_true.mp hev) s (mem_allVertices 3 3 s)
          rw [hs] at hev_s; simp only [Bool.not_true, Bool.false_or] at hev_s
          unfold vtype8 at hev_s
          generalize σ (edgeEast s) = e1 at hev_s ⊢
          generalize σ (edgeNorth s) = e2 at hev_s ⊢
          generalize σ (edgeWest s) = e3 at hev_s ⊢
          cases e1 <;> cases e2 <;> cases e3 <;> simp_all [localType8, rev8]
        let v00 : Vertex 3 3 := (⟨0, by decide⟩, ⟨0, by decide⟩)
        let v10 : Vertex 3 3 := (⟨1, by decide⟩, ⟨0, by decide⟩)
        let v20 : Vertex 3 3 := (⟨2, by decide⟩, ⟨0, by decide⟩)
        let v01 : Vertex 3 3 := (⟨0, by decide⟩, ⟨1, by decide⟩)
        let v11 : Vertex 3 3 := (⟨1, by decide⟩, ⟨1, by decide⟩)
        let v21 : Vertex 3 3 := (⟨2, by decide⟩, ⟨1, by decide⟩)
        let v22 : Vertex 3 3 := (⟨2, by decide⟩, ⟨2, by decide⟩)
        have h00 := hpairD_chi v00 (by decide)
        have h10 := hpairD_chi v10 (by decide)
        have h01 := hpairD_chi v01 (by decide)
        have h11 := hpairD_chi v11 (by decide)
        have h22 := hpairD_chi v22 (by decide)
        have hv20 := hvalid_at v20
        have hv21 := hvalid_at v21
        have hv22 := hvalid_at v22
        -- Unfold edges at all 7 vertices:
        have hp0 : finPred (⟨0, by decide⟩ : Fin 3) = ⟨2, by decide⟩ := by decide
        have hp1 : finPred (⟨1, by decide⟩ : Fin 3) = ⟨0, by decide⟩ := by decide
        have hp2 : finPred (⟨2, by decide⟩ : Fin 3) = ⟨1, by decide⟩ := by decide
        unfold edgeEast edgeWest at h00 h10 h01 h11 h22
        unfold edgeEast edgeWest edgeNorth edgeSouth at hv20 hv21 hv22
        dsimp only [v00, v10, v20, v01, v11, v21, v22] at h00 h10 h01 h11 h22 hv20 hv21 hv22
        simp only [hp0, hp1, hp2] at h00 h10 h01 h11 h22 hv20 hv21 hv22
        generalize σ (false, ⟨0, by decide⟩, ⟨0, by decide⟩) = a0 at h00 h10 hv20
        generalize σ (false, ⟨1, by decide⟩, ⟨0, by decide⟩) = a1 at h10 hv20
        generalize σ (false, ⟨2, by decide⟩, ⟨0, by decide⟩) = a2 at h00 hv20
        generalize σ (false, ⟨0, by decide⟩, ⟨1, by decide⟩) = b0 at h01 h11 hv21
        generalize σ (false, ⟨1, by decide⟩, ⟨1, by decide⟩) = b1 at h11 hv21
        generalize σ (false, ⟨2, by decide⟩, ⟨1, by decide⟩) = b2 at h01 hv21
        generalize σ (true,  ⟨2, by decide⟩, ⟨0, by decide⟩) = c0 at hv20 hv21
        generalize σ (true,  ⟨2, by decide⟩, ⟨1, by decide⟩) = c1 at hv21 hv22
        generalize σ (true,  ⟨2, by decide⟩, ⟨2, by decide⟩) = c2 at hv20 hv22
        rw [h22] at hv22
        have ha_xor : ∀ x0 x1 x2 : Bool, (x0 ^^ x2) = true → (x1 ^^ x0) = true → (x2 ^^ x1) = false := by decide
        have ha_eq := ha_xor a0 a1 a2 h00 h10
        have hb_eq := ha_xor b0 b1 b2 h01 h11
        rw [ha_eq] at hv20; rw [hb_eq] at hv21
        have hc_contra : ∀ x0 x1 x2 : Bool,
            false = (x0 ^^ x2) → false = (x1 ^^ x0) → true = (x2 ^^ x1) → False := by decide
        exact hc_contra c0 c1 c2 hv20 hv21 hv22

end Counterexamples



/-! ## Section 6: Reflection Symmetry (`C ↔ D`) and Master Complete Characterization Theorems -/

section MasterClassification
variable {F : Type} [AOF F]

/-! ### Reflection Symmetry `reflectYCfg` (swaps `C ↔ D`, fixes `A` and `B`, on ALL finite tori) -/

def revFin {n : Nat} (y : Fin n) : Fin n :=
  ⟨n - 1 - y.val, by have hy := y.isLt; omega⟩

theorem revFin_val {n : Nat} (y : Fin n) : (revFin y).val = n - 1 - y.val := rfl

theorem revFin_invol {n : Nat} (y : Fin n) : revFin (revFin y) = y := by
  apply Fin.ext; rw [revFin_val, revFin_val]; have hy := y.isLt; omega

theorem finPred_revFin_invol {n : Nat} (y : Fin n) :
    finPred (revFin (finPred (revFin y))) = y := by
  apply Fin.ext; rw [finPred_val, revFin_val, finPred_val, revFin_val]
  have hy := y.isLt
  by_cases h1 : n - 1 - y.val = 0
  · simp only [h1, ite_true]
    have h2 : n - 1 - (n - 1) = 0 := by omega
    simp only [h2, ite_true]; omega
  · simp only [h1, ite_false]
    have h2 : n - 1 - (n - 1 - y.val - 1) = y.val + 1 := by omega
    rw [h2]
    have h3 : ¬ (y.val + 1 = 0) := by omega
    simp only [h3, ite_false]; omega

theorem finPred_revFin_eq_revFin_succ {n : Nat} (y : Fin n) :
    revFin (finPred (revFin y)) = finSuccMod y := by
  apply Fin.ext; rw [revFin_val, finPred_val, revFin_val]; unfold finSuccMod
  have hy := y.isLt
  by_cases hlast : y.val + 1 < n
  · simp only [hlast, dite_true]
    have hne : ¬ (n - 1 - y.val = 0) := by omega
    simp only [hne, ite_false]; omega
  · simp only [hlast, dite_false]
    have h0 : n - 1 - y.val = 0 := by omega
    simp only [h0, ite_true]; omega

theorem revFin_finPred_eq {n : Nat} (y : Fin n) :
    finPred (revFin (finPred y)) = revFin y := by
  apply Fin.ext; rw [finPred_val, revFin_val, finPred_val, revFin_val]
  have hy := y.isLt
  by_cases hy0 : y.val = 0
  · simp only [hy0, ite_true]
    have h0 : n - 1 - (n - 1) = 0 := by omega
    simp only [h0, ite_true]; omega
  · simp only [hy0, ite_false]
    have hne : ¬ (n - 1 - (y.val - 1) = 0) := by omega
    simp only [hne, ite_false]; omega

def flipYEdge {m n : Nat} (e : Edge m n) : Edge m n :=
  if !e.1 then (false, e.2.1, revFin e.2.2) else (true, e.2.1, finPred (revFin e.2.2))

theorem flipYEdge_invol {m n : Nat} (e : Edge m n) : flipYEdge (flipYEdge e) = e := by
  rcases e with ⟨dir, x, y⟩
  cases dir with
  | false =>
    simp only [flipYEdge, Bool.not_false, ite_true, revFin_invol]
  | true =>
    simp only [flipYEdge, Bool.not_true, Bool.false_eq_true, ite_false, finPred_revFin_invol]

def reflectYCfg {m n : Nat} (σ : EdgeCfg m n) : EdgeCfg m n :=
  fun e => σ (flipYEdge e)

theorem reflectYCfg_invol {m n : Nat} (σ : EdgeCfg m n) :
    reflectYCfg (reflectYCfg σ) = σ := by
  funext e; unfold reflectYCfg; rw [flipYEdge_invol]

def swapCD : VertexPair → VertexPair
  | .A => .A | .B => .B | .C => .D | .D => .C

theorem reflectYCfg_edges {m n : Nat} (σ : EdgeCfg m n) (s : Vertex m n) :
    reflectYCfg σ (edgeEast (s.1, revFin s.2)) = σ (edgeEast s) ∧
    reflectYCfg σ (edgeWest (s.1, revFin s.2)) = σ (edgeWest s) ∧
    reflectYCfg σ (edgeNorth (s.1, revFin s.2)) = σ (edgeSouth s) ∧
    reflectYCfg σ (edgeSouth (s.1, revFin s.2)) = σ (edgeNorth s) := by
  simp only [reflectYCfg, flipYEdge, edgeEast, edgeWest, edgeNorth, edgeSouth,
             Bool.not_false, Bool.not_true, Bool.false_eq_true, ite_true, ite_false,
             revFin_invol, finPred_revFin_invol, and_self]

theorem reflectYCfg_valid {m n : Nat} (σ : EdgeCfg m n) :
    isValid8vx (reflectYCfg σ) = isValid8vx σ := by
  let permV : Vertex m n → Vertex m n := fun s => (s.1, revFin s.2)
  have hpinv : ∀ s, permV (permV s) = s := fun ⟨x, y⟩ => by simp [permV, revFin_invol]
  have hloc : ∀ s : Vertex m n, vertexValid (reflectYCfg σ) (permV s) = vertexValid σ s := by
    intro s; unfold vertexValid; dsimp only [permV]
    have ⟨hE, hW, hN, hS⟩ := reflectYCfg_edges σ s
    rw [hE, hW, hN, hS]
    cases σ (edgeEast s) <;> cases σ (edgeNorth s) <;> cases σ (edgeWest s) <;> cases σ (edgeSouth s) <;> rfl
  unfold isValid8vx
  cases h : (allVertices m n).all (vertexValid σ) with
  | true =>
    rw [List.all_eq_true]; intro s _
    have h1 := (List.all_eq_true.mp h) (permV s) (mem_allVertices m n _)
    have h2 := hloc (permV s)
    rw [hpinv s] at h2; rw [h2]; exact h1
  | false =>
    cases h2 : (allVertices m n).all (vertexValid (reflectYCfg σ)) with
    | false => rfl
    | true =>
      exfalso
      have hall : (allVertices m n).all (vertexValid σ) = true := by
        rw [List.all_eq_true]; intro s _
        rw [← hloc s]
        exact (List.all_eq_true.mp h2) (permV s) (mem_allVertices m n _)
      rw [hall] at h; cases h

theorem vpair_reflectY {m n : Nat} (σ : EdgeCfg m n) (hv : isValid8vx σ = true) (s : Vertex m n) :
    vpair (reflectYCfg σ) (s.1, revFin s.2) = swapCD (vpair σ s) := by
  have hvs := (List.all_eq_true.mp hv) s (mem_allVertices m n s)
  unfold vertexValid at hvs
  have ⟨hE, hW, hN, hS⟩ := reflectYCfg_edges σ s
  unfold vpair vtype8
  rw [hE, hW, hN, hS]
  generalize σ (edgeEast s) = e1 at hvs ⊢
  generalize σ (edgeNorth s) = e2 at hvs ⊢
  generalize σ (edgeWest s) = e3 at hvs ⊢
  generalize σ (edgeSouth s) = e4 at hvs ⊢
  cases e1 <;> cases e2 <;> cases e3 <;> cases e4 <;> simp_all [localType8, pairOf, swapCD]

theorem covPairSet_swapCD (m n : Nat) (a b c d : F) (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) :
    covPairSet m n a b c d P C1 C2 =
    covPairSet m n a b d c (fun p => P (swapCD p))
      (fun s => C1 (s.1, revFin s.2)) (fun s => C2 (s.1, revFin s.2)) := by
  let permV : Vertex m n → Vertex m n := fun s => (s.1, revFin s.2)
  have hpinv : ∀ s, permV (permV s) = s := fun ⟨x, y⟩ => by simp [permV, revFin_invol]
  have hperm : ((allVertices m n).map permV).Perm (allVertices m n) := by
    have hnd : ((allVertices m n).map permV).Nodup :=
      nodup_map_on (nodup_allVertices m n)
        (fun s1 _ s2 _ h => by have := congrArg permV h; rw [hpinv, hpinv] at this; exact this)
    exact (List.perm_ext_iff_of_nodup hnd (nodup_allVertices m n)).mpr (fun s =>
      ⟨fun _ => mem_allVertices m n s, fun _ => List.mem_map.mpr ⟨permV s, mem_allVertices m n _, hpinv s⟩⟩)
  have hW : ∀ σ : EdgeCfg m n, cfgWeight a b c d (reflectYCfg σ) = cfgWeight a b d c σ := by
    intro σ; unfold cfgWeight rawWeight
    rw [reflectYCfg_valid]
    cases hv : isValid8vx σ with
    | false => rfl
    | true =>
      rw [← fprod_perm hperm, fprod_map]
      apply fprod_congr; intro s _
      dsimp only [permV]; rw [vpair_reflectY σ hv s]
      cases vpair σ s <;> rfl
  have hE : ∀ (C : Vertex m n → Bool) (σ : EdgeCfg m n), isValid8vx σ = true →
      inPairSetEvent P C (reflectYCfg σ) =
      inPairSetEvent (fun p => P (swapCD p)) (fun s => C (s.1, revFin s.2)) σ := by
    intro C σ hv; unfold inPairSetEvent
    have hall_iff : ∀ (q1 q2 : Vertex m n → Bool),
        (∀ s, q1 (permV s) = q2 s) →
        (allVertices m n).all q1 = (allVertices m n).all q2 := by
      intro q1 q2 hq
      cases h1 : (allVertices m n).all q1 with
      | true =>
        symm; rw [List.all_eq_true]; intro s _
        rw [← hq s]; exact (List.all_eq_true.mp h1) (permV s) (mem_allVertices m n _)
      | false =>
        cases h2 : (allVertices m n).all q2 with
        | false => rfl
        | true =>
          exfalso
          have : (allVertices m n).all q1 = true := by
            rw [List.all_eq_true]; intro s _
            have := (List.all_eq_true.mp h2) (permV s) (mem_allVertices m n _)
            rw [← hq (permV s), hpinv s] at this; exact this
          rw [this] at h1; cases h1
    apply hall_iff; intro s
    dsimp only [permV]; rw [vpair_reflectY σ hv s]
  have hZ : ZPart m n a b c d = ZPart m n a b d c := by
    unfold ZPart
    rw [← fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n) reflectYCfg reflectYCfg_invol]
    exact fsum_congr (fun σ _ => hW σ)
  have hZP : ∀ C, ZPairSet m n a b c d P C =
      ZPairSet m n a b d c (fun p => P (swapCD p)) (fun s => C (s.1, revFin s.2)) := by
    intro C; unfold ZPairSet
    rw [← fsum_involution (nodup_allEdgeCfgs m n) (mem_allEdgeCfgs m n) reflectYCfg reflectYCfg_invol]
    apply fsum_congr; intro σ _
    cases hv : isValid8vx σ with
    | false =>
      have hw1 : cfgWeight a b c d (reflectYCfg σ) = fzero := by unfold cfgWeight; rw [reflectYCfg_valid, hv]; rfl
      have hw2 : cfgWeight a b d c σ = fzero := by unfold cfgWeight; rw [hv]; rfl
      rw [hw1, hw2]; simp
    | true =>
      rw [hE C σ hv, hW σ]
  have hunion : (fun s => unionSet C1 C2 (s.1, revFin s.2)) =
      unionSet (fun s => C1 (s.1, revFin s.2)) (fun s => C2 (s.1, revFin s.2)) := rfl
  unfold covPairSet
  rw [hZ, hZP C1, hZP C2, hZP (unionSet C1 C2), hunion]

/-! ### Complete Characterization on Even Tori (`T_{2m, 2n}`) -/

/-- All Björnberg–Lees Theorem 1.1 single-pair and two-pair GKS inequalities hold
    simultaneously on all even tori `T_{2m, 2n}` (`m, n ≥ 1`) for all subsets `C1, C2`. -/
def AllGKSHoldEven (a b c d : F) : Prop :=
  ∀ (m n : Nat), 0 < m → 0 < n →
    (∀ (η : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
      fzero ≼ covSingle (2 * m) (2 * n) a b c d η C1 C2) ∧
    (∀ (η ν : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
      fzero ≼ covDouble (2 * m) (2 * n) a b c d η ν C1 C2)

/-- Existence of an explicit even-torus single-type GKS counterexample. -/
def ExistsEvenSingleFail (a b c d : F) : Prop :=
  ∃ (m n : Nat), 0 < m ∧ 0 < n ∧
    ∃ (η : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
      covSingle (2 * m) (2 * n) a b c d η C1 C2 ≺ fzero

/-- Helper: representative `VertexType8` for any `VertexPair`. -/
def repOfPair : VertexPair → VertexType8
  | .A => .I | .B => .III | .C => .V | .D => .VII

theorem pairOf_repOfPair (p : VertexPair) : pairOf (repOfPair p) = p := by
  cases p <;> rfl

/-- Gauge transfers of `ExistsEvenSingleFail` under the full `D_8` symmetry group! -/
theorem fail_swapAB {a b c d : F} (h : ExistsEvenSingleFail b a d c) :
    ExistsEvenSingleFail a b c d := by
  rcases h with ⟨m, n, hm, hn, η, C1, C2, hlt⟩
  refine ⟨m, n, hm, hn, repOfPair (swapAB (pairOf η)), C1, C2, ?_⟩
  rw [covSingle_eq_covPairSet, covPairSet_swapAB]
  have hfun : (fun p => (swapAB p == pairOf (repOfPair (swapAB (pairOf η))))) =
              (fun p => p == pairOf η) := by
    funext p; rw [pairOf_repOfPair]; cases p <;> cases η <;> rfl
  rw [hfun, ← covSingle_eq_covPairSet]; exact hlt

theorem fail_swapAC {a b c d : F} (h : ExistsEvenSingleFail c d a b) :
    ExistsEvenSingleFail a b c d := by
  rcases h with ⟨m, n, hm, hn, η, C1, C2, hlt⟩
  refine ⟨m, n, hm, hn, repOfPair (swapAC (pairOf η)), C1, C2, ?_⟩
  rw [covSingle_eq_covPairSet, covPairSet_swapAC]
  have hfun : (fun p => (swapAC p == pairOf (repOfPair (swapAC (pairOf η))))) =
              (fun p => p == pairOf η) := by
    funext p; rw [pairOf_repOfPair]; cases p <;> cases η <;> rfl
  rw [hfun, ← covSingle_eq_covPairSet]; exact hlt

theorem fail_swapCD {a b c d : F} (h : ExistsEvenSingleFail a b d c) :
    ExistsEvenSingleFail a b c d := by
  rcases h with ⟨m, n, hm, hn, η, C1, C2, hlt⟩
  refine ⟨m, n, hm, hn, repOfPair (swapCD (pairOf η)),
          fun s => C1 (s.1, revFin s.2), fun s => C2 (s.1, revFin s.2), ?_⟩
  rw [covSingle_eq_covPairSet, covPairSet_swapCD]
  have hfun : (fun p => (swapCD p == pairOf (repOfPair (swapCD (pairOf η))))) =
              (fun p => p == pairOf η) := by
    funext p; rw [pairOf_repOfPair]; cases p <;> cases η <;> rfl
  have hC1 : (fun s : Vertex (2 * m) (2 * n) => C1 (s.1, revFin (revFin s.2))) = C1 := by
    funext s; rw [revFin_invol]
  have hC2 : (fun s : Vertex (2 * m) (2 * n) => C2 (s.1, revFin (revFin s.2))) = C2 := by
    funext s; rw [revFin_invol]
  rw [hfun, hC1, hC2, ← covSingle_eq_covPairSet]; exact hlt

theorem fail_swapAB_only {a b c d : F} (h : ExistsEvenSingleFail b a c d) :
    ExistsEvenSingleFail a b c d :=
  fail_swapAB (fail_swapCD h)

/-- Helper: algebraic identity `(a²+b²+2cd) - (2ab+c²+d²) = (a-b)² - (c-d)²`. -/
private theorem lam_diff_eq (a b c d : F) :
    ((a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ d ⊞ c ⊠ d)) ⊟ ((a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ d ⊠ d)) =
    (a ⊟ b) ⊠ (a ⊟ b) ⊟ (c ⊟ d) ⊠ (c ⊟ d) := by
  have hsq : ∀ p q : F, (p ⊠ p ⊞ q ⊠ q) ⊟ (p ⊠ q ⊞ p ⊠ q) = (p ⊟ q) ⊠ (p ⊟ q) := fun p q => by
    unfold fsub; simp only [fleft_distrib, fright_distrib, fmul_neg, fneg_mul, fneg_neg, fneg_add]
    rw [fmul_comm q p]
    generalize p ⊠ p = P2; generalize q ⊠ q = Q2; generalize fneg (p ⊠ q) = N
    rw [fadd_assoc P2 Q2, fadd_comm Q2 (N ⊞ N), ← fadd_assoc P2,
        ← fadd_assoc P2 N N, fadd_assoc (P2 ⊞ N) N Q2]
  rw [← hsq a b, ← hsq c d]
  generalize a ⊠ a ⊞ b ⊠ b = U; generalize c ⊠ d ⊞ c ⊠ d = V
  generalize a ⊠ b ⊞ a ⊠ b = X; generalize c ⊠ c ⊞ d ⊠ d = Y
  unfold fsub; simp only [fneg_add, fneg_neg]
  rw [fadd_assoc U V (fneg X ⊞ fneg Y), ← fadd_assoc V (fneg X) (fneg Y), fadd_comm V (fneg X),
      fadd_assoc (fneg X) V (fneg Y), ← fadd_assoc U (fneg X) (V ⊞ fneg Y), fadd_comm V (fneg Y)]

/-- Core Regime 1 exhaustion: if `λ₃ > λ₁` and `(a,b,c,d) ∉ S_even`, then an even-torus single-type
    GKS counterexample exists! -/
private theorem exists_fail_of_lam3_gt_lam1 {a b c d : F}
    (ha : fzero ≼ a) (hb : fzero ≼ b) (hc : fzero ≼ c) (hd : fzero ≼ d)
    (hlam : (a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ d ⊞ c ⊠ d) ≺ (a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ d ⊠ d))
    (hnotS : ¬ InSEven a b c d) :
    ExistsEvenSingleFail a b c d := by
  -- Subcase 1a: a > 0 and b > 0 -> cov_2x2k_adj_row_A_neg directly!
  cases Classical.em (a ≠ fzero ∧ b ≠ fzero) with
  | inl hboth =>
    obtain ⟨hanz, hbnz⟩ := hboth
    obtain ⟨k, hk, C1, C2, hneg⟩ :=
      cov_2x2k_adj_row_A_neg (flt_of_le_of_ne ha (Ne.symm hanz)) (flt_of_le_of_ne hb (Ne.symm hbnz)) hc hd hlam
    exact ⟨1, k, by decide, hk, .I, C1, C2, hneg⟩
  | inr hnotboth =>
    -- At least one of a, b is 0! Helper for `b = 0` and `c > d ≥ 0`!
    have hcore : ∀ {a' c' d' : F}, fzero ≼ a' → fzero ≼ c' → fzero ≼ d' → d' ≺ c' →
        a' ⊠ a' ⊞ (c' ⊠ d' ⊞ c' ⊠ d') ≺ c' ⊠ c' ⊞ d' ⊠ d' →
        ¬ InSEven a' fzero c' d' → ExistsEvenSingleFail a' fzero c' d' := by
      intro a' c' d' ha' hc' hd' hd'c' hlt' hnotS'
      -- Show a' < c' - d' (from a'^2 < (c' - d')^2)!
      have ha'_lt : a' ≺ c' ⊟ d' := by
        have hsq_lt : a' ⊠ a' ≺ (c' ⊟ d') ⊠ (c' ⊟ d') := by
          rw [← fsub_pos]
          have h1 := lam_diff_eq a' fzero c' d'
          simp only [fmul_zero, fadd_zero, fzero_add, fsub_zero] at h1
          have hneg : (a' ⊠ a' ⊞ (c' ⊠ d' ⊞ c' ⊠ d')) ⊟ (c' ⊠ c' ⊞ d' ⊠ d') ≺ fzero := by
            have := fadd_lt_add_right (fneg (c' ⊠ c' ⊞ d' ⊠ d')) hlt'; rw [fadd_right_neg] at this; exact this
          rw [h1] at hneg
          have hflip : fneg (a' ⊠ a' ⊟ (c' ⊟ d') ⊠ (c' ⊟ d')) = (c' ⊟ d') ⊠ (c' ⊟ d') ⊟ a' ⊠ a' := by
            unfold fsub; rw [fneg_add, fneg_neg, fadd_comm]
          rw [← hflip]
          have := fadd_lt_add_left (fneg (a' ⊠ a' ⊟ (c' ⊟ d') ⊠ (c' ⊟ d'))) hneg
          rw [fadd_left_neg, fadd_zero] at this; exact this
        cases flt_or_ge a' (c' ⊟ d') with
        | inl h => exact h
        | inr hge =>
          have hcd0 : fzero ≼ c' ⊟ d' := fle_of_lt (fsub_pos.mpr hd'c')
          have hsq_ge : (c' ⊟ d') ⊠ (c' ⊟ d') ≼ a' ⊠ a' :=
            fle_trans (fmul_le_mul_of_nonneg_right hge hcd0) (fmul_le_mul_of_nonneg_left hge ha')
          exact absurd hsq_ge (flt_iff.mp hsq_lt).2
      -- Split on d' = 0 vs d' > 0!
      cases Classical.em (d' = fzero) with
      | inl hd'0 =>
        subst hd'0; rw [fsub_zero] at ha'_lt
        cases Classical.em (a' = fzero) with
        | inl ha'0 =>
          subst ha'0; exfalso; apply hnotS'
          right; right; right; left; exact ⟨rfl, rfl, hd'c', rfl⟩
        | inr ha'nz =>
          -- (a', 0, c', 0) with 0 < a' < c' -> swapAC gives (c', 0, a', 0) -> cov_4x4_diag_AC_neg!
          apply fail_swapAC
          obtain ⟨C1, C2, hneg⟩ := cov_4x4_diag_AC_neg (flt_of_le_of_ne ha' (Ne.symm ha'nz)) ha'_lt
          exact ⟨2, 2, by decide, by decide, .V, C1, C2, hneg⟩
      | inr hd'nz =>
        -- (a', 0, c', d') with c' > d' > 0 and a' < c' - d' -> swapAC gives (c', d', a', 0) -> cov_2x2_single_B_neg!
        apply fail_swapAC
        have hdom : a' ⊞ fzero ≼ c' ⊟ d' := by rw [fadd_zero]; exact fle_of_lt ha'_lt
        obtain ⟨C1, C2, hneg⟩ :=
          cov_2x2_single_B_neg (flt_of_le_of_ne hd' (Ne.symm hd'nz)) hd'c' ha' (fle_refl fzero) hdom
        exact ⟨1, 1, by decide, by decide, .III, C1, C2, hneg⟩
    -- Reduce general (a = 0 ∨ b = 0) and (c ≠ d) to hcore using swapAB_only and swapCD!
    have hcd_ne : c ≠ d := by
      intro heq; subst heq
      have h1 := lam_diff_eq a b c c
      rw [fsub_self, fzero_mul, fsub_zero] at h1
      have hnn : fzero ≼ ((a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ c ⊞ c ⊠ c)) ⊟ ((a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ c ⊠ c)) := by
        rw [h1]; exact fsq_nonneg (a ⊟ b)
      have hneg : ((a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ c ⊞ c ⊠ c)) ⊟ ((a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ c ⊠ c)) ≺ fzero := by
        have := fadd_lt_add_right (fneg ((a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ c ⊠ c))) hlam
        rw [fadd_right_neg] at this; exact this
      exact (flt_iff.mp hneg).2 hnn
    have ha_or_b : a = fzero ∨ b = fzero := by
      cases Classical.em (a = fzero) with
      | inl h => exact Or.inl h
      | inr hanz =>
        cases Classical.em (b = fzero) with
        | inl h => exact Or.inr h
        | inr hbnz => exact absurd ⟨hanz, hbnz⟩ hnotboth
    -- Helper: InSEven is preserved under swapCD and swapAB_only!
    have hS_swapCD : ∀ x y z w : F, InSEven x y w z → InSEven x y z w := by
      intro x y z w h; unfold InSEven at h ⊢
      rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
      · left; exact ⟨h1, h2, h3.trans h4, h4.symm⟩
      · right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; right; right; right; left; exact ⟨h1, h2, h4 ▸ h3, h4.symm⟩
      · right; right; right; right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; right; right; right; right; right; right; right; exact ⟨h1, h2, h4, h3⟩
      · right; right; right; right; right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
    have hS_swapAB_only : ∀ x y z w : F, InSEven y x z w → InSEven x y z w := by
      intro x y z w h; unfold InSEven at h ⊢
      rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
      · left; exact ⟨h2 ▸ h1, h2.symm, h2.trans h3, h4⟩
      · right; right; left; exact ⟨h2, h1, h3, h4⟩
      · right; left; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; left; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; right; right; left; exact ⟨h2 ▸ h1, h2.symm, h3, h4⟩
      · right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; right; right; right; right; right; right; right; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
      · right; right; right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
    rcases ha_or_b with ha0 | hb0
    · subst ha0
      apply fail_swapAB_only
      simp only [fzero_mul, fmul_zero, fzero_add] at hlam
      cases flt_or_ge d c with
      | inl hdc => exact hcore hb hc hd hdc hlam (fun h => hnotS (hS_swapAB_only _ _ _ _ h))
      | inr hcd =>
        have hcd_lt : c ≺ d := flt_of_le_of_ne hcd hcd_ne
        apply fail_swapCD
        have hlam' : b ⊠ b ⊞ (d ⊠ c ⊞ d ⊠ c) ≺ d ⊠ d ⊞ c ⊠ c := by
          rw [fmul_comm d c, fadd_comm (d ⊠ d)]; exact hlam
        exact hcore hb hd hc hcd_lt hlam' (fun h => hnotS (hS_swapAB_only _ _ _ _ (hS_swapCD _ _ _ _ h)))
    · subst hb0
      simp only [fmul_zero, fadd_zero, fzero_add] at hlam
      cases flt_or_ge d c with
      | inl hdc => exact hcore ha hc hd hdc hlam hnotS
      | inr hcd =>
        have hcd_lt : c ≺ d := flt_of_le_of_ne hcd hcd_ne
        apply fail_swapCD
        have hlam' : a ⊠ a ⊞ (d ⊠ c ⊞ d ⊠ c) ≺ d ⊠ d ⊞ c ⊠ c := by
          rw [fmul_comm d c, fadd_comm (d ⊠ d)]; exact hlam
        exact hcore ha hd hc hcd_lt hlam' (fun h => hnotS (hS_swapCD _ _ _ _ h))

/-- **Master Negative Theorem**: for EVERY `(a, b, c, d) ≥ 0` not all zero outside `S_even`,
    there exists an explicit even torus `T_{2m, 2n}` and single-type event violating Theorem 1.1! -/
theorem exists_even_fail_of_not_inSEven {a b c d : F}
    (ha : fzero ≼ a) (hb : fzero ≼ b) (hc : fzero ≼ c) (hd : fzero ≼ d)
    (hnz : ¬ (a = fzero ∧ b = fzero ∧ c = fzero ∧ d = fzero))
    (hnotS : ¬ InSEven a b c d) :
    ExistsEvenSingleFail a b c d := by
  let L1 := (a ⊠ a ⊞ b ⊠ b) ⊞ (c ⊠ d ⊞ c ⊠ d)
  let L3 := (a ⊠ b ⊞ a ⊠ b) ⊞ (c ⊠ c ⊞ d ⊠ d)
  -- Helper: InSEven symmetry under swapAC, swapCD, swapAB_only
  have hS_swapAC : ∀ x y z w : F, InSEven z w x y → InSEven x y z w := by
    intro x y z w h; unfold InSEven at h ⊢
    rcases h with ⟨ht, rfl, rfl, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩ | ⟨rfl, ht, rfl, rfl⟩ |
                  ⟨rfl, rfl, ht, rfl⟩ | ⟨rfl, rfl, rfl, ht⟩ | ⟨ht, rfl, rfl, rfl⟩ |
                  ⟨rfl, rfl, ht, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩ | ⟨ht, rfl, rfl, rfl⟩ |
                  ⟨rfl, ht, rfl, rfl⟩ | ⟨rfl, ht, rfl, rfl⟩
    · left; exact ⟨ht, rfl, rfl, rfl⟩
    · right; right; right; left; exact ⟨rfl, rfl, ht, rfl⟩
    · right; right; right; right; left; exact ⟨rfl, rfl, rfl, ht⟩
    · right; left; exact ⟨ht, rfl, rfl, rfl⟩
    · right; right; left; exact ⟨rfl, ht, rfl, rfl⟩
    · right; right; right; right; right; right; left; exact ⟨rfl, rfl, ht, rfl⟩
    · right; right; right; right; right; left; exact ⟨ht, rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; left; exact ⟨ht, rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; left; exact ⟨rfl, ht, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; left; exact ⟨ht, rfl, rfl, rfl⟩
    · right; right; right; right; right; right; right; right; right; right; exact ⟨rfl, ht, rfl, rfl⟩
  have hS_swapCD : ∀ x y z w : F, InSEven x y w z → InSEven x y z w := by
    intro x y z w h; unfold InSEven at h ⊢
    rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
    · left; exact ⟨h1, h2, h3.trans h4, h4.symm⟩
    · right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; right; right; right; left; exact ⟨h1, h2, h4 ▸ h3, h4.symm⟩
    · right; right; right; right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; right; right; right; right; right; right; right; exact ⟨h1, h2, h4, h3⟩
    · right; right; right; right; right; right; right; right; right; left; exact ⟨h1, h2, h4, h3⟩
  have hS_swapAB_only : ∀ x y z w : F, InSEven y x z w → InSEven x y z w := by
    intro x y z w h; unfold InSEven at h ⊢
    rcases h with ⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩|⟨h1,h2,h3,h4⟩
    · left; exact ⟨h2 ▸ h1, h2.symm, h2.trans h3, h4⟩
    · right; right; left; exact ⟨h2, h1, h3, h4⟩
    · right; left; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; left; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; right; right; left; exact ⟨h2 ▸ h1, h2.symm, h3, h4⟩
    · right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; right; right; right; right; right; right; right; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
    · right; right; right; right; right; right; right; right; left; exact ⟨h2, h1, h3, h4⟩
  -- Trichotomy on L1 vs L3!
  cases flt_or_ge L1 L3 with
  | inl hlt =>
    exact exists_fail_of_lam3_gt_lam1 ha hb hc hd hlt hnotS
  | inr hge =>
    cases flt_or_ge L3 L1 with
    | inl hgt =>
      -- L3 < L1: apply swapAC!
      apply fail_swapAC
      have hlam' : (c ⊠ c ⊞ d ⊠ d) ⊞ (a ⊠ b ⊞ a ⊠ b) ≺ (c ⊠ d ⊞ c ⊠ d) ⊞ (a ⊠ a ⊞ b ⊠ b) := by
        rw [fadd_comm (c ⊠ c ⊞ d ⊠ d), fadd_comm (c ⊠ d ⊞ c ⊠ d)]; exact hgt
      exact exists_fail_of_lam3_gt_lam1 hc hd ha hb hlam' (fun h => hnotS (hS_swapAC _ _ _ _ h))
    | inr hle =>
      -- Regime 3: L1 = L3, so (a - b)^2 = (c - d)^2!
      have hL_eq : L1 = L3 := fle_antisymm hle hge
      have hsq_eq : (a ⊟ b) ⊠ (a ⊟ b) = (c ⊟ d) ⊠ (c ⊟ d) := by
        have h1 := lam_diff_eq a b c d
        have h0 : L1 ⊟ L3 = fzero := by rw [hL_eq, fsub_self]
        rw [h0] at h1
        have h2 := congrArg (fun z => z ⊞ (c ⊟ d) ⊠ (c ⊟ d)) h1.symm
        unfold fsub at h2; rw [fadd_assoc, fadd_left_neg, fadd_zero, fzero_add] at h2
        exact h2
      -- Case 3a: a = b (hence c = d)!
      cases Classical.em (a = b) with
      | inl hab =>
        subst hab
        rw [fsub_self, fzero_mul] at hsq_eq
        have hcd : c = d := by
          cases Classical.em (c ⊟ d = fzero) with
          | inl h0 =>
            have h1 := congrArg (fun z => z ⊞ d) h0
            unfold fsub at h1; rw [fadd_assoc, fadd_left_neg, fadd_zero, fzero_add] at h1; exact h1
          | inr hne => exact absurd hsq_eq.symm (fmul_ne_zero hne hne)
        subst hcd
        cases Classical.em (a = fzero) with
        | inl ha0 =>
          subst ha0
          cases Classical.em (c = fzero) with
          | inl hc0 => exact absurd ⟨rfl, rfl, hc0, hc0⟩ hnz
          | inr hcnz =>
            exfalso; apply hnotS; right; right; right; right; right; right; left
            exact ⟨rfl, rfl, flt_of_le_of_ne hc (Ne.symm hcnz), rfl⟩
        | inr hanz =>
          cases Classical.em (c = fzero) with
          | inl hc0 =>
            subst hc0; exfalso; apply hnotS; right; right; right; right; right; left
            exact ⟨flt_of_le_of_ne ha (Ne.symm hanz), rfl, rfl, rfl⟩
          | inr hcnz =>
            have hapos := flt_of_le_of_ne ha (Ne.symm hanz)
            have hcpos := flt_of_le_of_ne hc (Ne.symm hcnz)
            cases flt_or_ge c a with
            | inl hca =>
              obtain ⟨C1, C2, hneg⟩ := cov_2x4_single_C_eq_neg hcpos hca
              exact ⟨1, 2, by decide, by decide, .V, C1, C2, hneg⟩
            | inr hac =>
              cases flt_or_ge a c with
              | inl hac_lt =>
                apply fail_swapAC
                obtain ⟨C1, C2, hneg⟩ := cov_2x4_single_C_eq_neg hapos hac_lt
                exact ⟨1, 2, by decide, by decide, .V, C1, C2, hneg⟩
              | inr hca_le =>
                have heq := fle_antisymm hac hca_le
                subst heq; exfalso; apply hnotS; left; exact ⟨hapos, rfl, rfl, rfl⟩
      | inr hab_ne =>
        -- Case 3b: a ≠ b, hence c ≠ d and |a - b| = |c - d| > 0!
        have hcd_ne : c ≠ d := by
          intro hcd; subst hcd; rw [fsub_self, fzero_mul] at hsq_eq
          have hab0 : a ⊟ b = fzero := by
            cases Classical.em (a ⊟ b = fzero) with
            | inl h => exact h
            | inr hne => exact absurd hsq_eq (fmul_ne_zero hne hne)
          have h1 := congrArg (fun z => z ⊞ b) hab0
          unfold fsub at h1; rw [fadd_assoc, fadd_left_neg, fadd_zero, fzero_add] at h1
          exact hab_ne h1
        -- Core helper for `a' > b' ≥ 0`, `c' > d' ≥ 0`, `a' - b' = c' - d'`, `¬ InSEven a' b' c' d'`!
        have hcore3b : ∀ {a' b' c' d' : F}, fzero ≼ b' → b' ≺ a' → fzero ≼ d' → d' ≺ c' →
            (a' ⊟ b') ⊠ (a' ⊟ b') = (c' ⊟ d') ⊠ (c' ⊟ d') → ¬ InSEven a' b' c' d' →
            ExistsEvenSingleFail a' b' c' d' := by
          intro a' b' c' d' hb' hba' hd' hdc' hsq' hnotS'
          have hdiff : a' ⊟ b' = c' ⊟ d' := by
            have hp1 : fzero ≺ a' ⊟ b' := fsub_pos.mpr hba'
            have hp2 : fzero ≺ c' ⊟ d' := fsub_pos.mpr hdc'
            have hfac : ((a' ⊟ b') ⊟ (c' ⊟ d')) ⊠ ((a' ⊟ b') ⊞ (c' ⊟ d')) = fzero := by
              have hdiff2 : ∀ p q : F, (p ⊟ q) ⊠ (p ⊞ q) = p ⊠ p ⊟ q ⊠ q := fun p q => by
                unfold fsub; simp only [fleft_distrib, fright_distrib, fneg_mul]
                rw [fmul_comm q p, fadd_assoc (p ⊠ p), ← fadd_assoc (fneg (p ⊠ q)) (p ⊠ q),
                    fadd_left_neg, fzero_add]
              rw [hdiff2, hsq', fsub_self]
            have hsum_nz : (a' ⊟ b') ⊞ (c' ⊟ d') ≠ fzero := Ne.symm (fne_of_lt (fadd_pos hp1 hp2))
            have hsub0 : (a' ⊟ b') ⊟ (c' ⊟ d') = fzero := by
              cases Classical.em ((a' ⊟ b') ⊟ (c' ⊟ d') = fzero) with
              | inl h => exact h
              | inr hne => exact absurd hfac (fmul_ne_zero hne hsum_nz)
            have h1 := congrArg (fun z => z ⊞ (c' ⊟ d')) hsub0
            unfold fsub at h1; rw [fadd_assoc, fadd_left_neg, fadd_zero, fzero_add] at h1; exact h1
          cases Classical.em (b' = fzero) with
          | inr hb'nz =>
            obtain ⟨k, hk, C1, C2, hneg⟩ :=
              cov_2x2k_1v2row_B_neg (flt_of_le_of_ne hb' (Ne.symm hb'nz)) hba' hd' hdc' hdiff
            exact ⟨1, k, by decide, hk, .III, C1, C2, hneg⟩
          | inl hb'0 =>
            subst hb'0
            cases Classical.em (d' = fzero) with
            | inl hd'0 =>
              subst hd'0; rw [fsub_zero, fsub_zero] at hdiff
              exfalso; apply hnotS'; right; right; right; right; right; right; right; left
              exact ⟨hba', rfl, hdiff, rfl⟩
            | inr hd'nz =>
              -- (a', 0, c', d') with d' > 0 -> swapAC gives (c', d', a', 0) -> cov_2x2k_1v2row_B_neg!
              apply fail_swapAC
              obtain ⟨k, hk, C1, C2, hneg⟩ :=
                cov_2x2k_1v2row_B_neg (flt_of_le_of_ne hd' (Ne.symm hd'nz)) hdc' (fle_refl fzero) hba' hdiff.symm
              exact ⟨1, k, by decide, hk, .III, C1, C2, hneg⟩
        -- Orient (a, b) and (c, d) into `a' > b'` and `c' > d'` via `swapAB_only` and `swapCD`!
        have hsq_symm : ∀ p q : F, (q ⊟ p) ⊠ (q ⊟ p) = (p ⊟ q) ⊠ (p ⊟ q) := fun p q => by
          have hneg : q ⊟ p = fneg (p ⊟ q) := by unfold fsub; rw [fneg_add, fneg_neg, fadd_comm]
          rw [hneg, fneg_mul, fmul_neg, fneg_neg]
        cases flt_or_ge b a with
        | inl hba =>
          cases flt_or_ge d c with
          | inl hdc => exact hcore3b hb hba hd hdc hsq_eq hnotS
          | inr hcd =>
            apply fail_swapCD
            exact hcore3b hb hba hc (flt_of_le_of_ne hcd hcd_ne)
              (by rw [hsq_symm c d]; exact hsq_eq) (fun h => hnotS (hS_swapCD _ _ _ _ h))
        | inr hab =>
          apply fail_swapAB_only
          have hab_lt : a ≺ b := flt_of_le_of_ne hab hab_ne
          cases flt_or_ge d c with
          | inl hdc =>
            exact hcore3b ha hab_lt hd hdc
              (by rw [hsq_symm a b]; exact hsq_eq) (fun h => hnotS (hS_swapAB_only _ _ _ _ h))
          | inr hcd =>
            apply fail_swapCD
            exact hcore3b ha hab_lt hc (flt_of_le_of_ne hcd hcd_ne)
              (by rw [hsq_symm a b, hsq_symm c d]; exact hsq_eq)
              (fun h => hnotS (hS_swapAB_only _ _ _ _ (hS_swapCD _ _ _ _ h)))

/-- **MAIN THEOREM 1 (Complete Simultaneous Characterization on Even Tori)**:
    Over ANY Archimedean ordered field `F` and ANY non-negative weight tuple `(a, b, c, d) ≠ (0,0,0,0)`,
    ALL Björnberg–Lees Theorem 1.1 single-pair and two-pair GKS correlation inequalities hold across
    ALL even tori `T_{2m, 2n}` (`m, n ≥ 1`) and ALL subsets `C1, C2 ⊆ V`
    **IF AND ONLY IF** `(a, b, c, d) ∈ S_even` (the 11 rays: uniform `(t,t,t,t)`, 4 pure 1-weight rays,
    and 6 equal 2-weight rays)! -/
theorem main_characterization_even_tori {a b c d : F}
    (ha : fzero ≼ a) (hb : fzero ≼ b) (hc : fzero ≼ c) (hd : fzero ≼ d)
    (hnz : ¬ (a = fzero ∧ b = fzero ∧ c = fzero ∧ d = fzero)) :
    AllGKSHoldEven a b c d ↔ InSEven a b c d := by
  constructor
  · intro hall
    apply Classical.byContradiction; intro hnotS
    obtain ⟨m, n, hm, hn, η, C1, C2, hneg⟩ := exists_even_fail_of_not_inSEven ha hb hc hd hnz hnotS
    have hge := (hall m n hm hn).1 η C1 C2
    exact (flt_iff.mp hneg).2 hge
  · intro hS m n _ _
    constructor
    · intro η C1 C2; exact (all_ineq_hold_on_S_even m n hS η η C1 C2).1
    · intro η ν C1 C2; exact (all_ineq_hold_on_S_even m n hS η ν C1 C2).2

/-- **MAIN THEOREM 2 (Strictly Positive Weights `a, b, c, d > 0`)**:
    For strictly positive vertex weights `(a, b, c, d) ∈ F_{>0}^4`, Björnberg–Lees Theorem 1.1 holds
    simultaneously for all vertex types on all even tori **IF AND ONLY IF** the weights are uniform
    (`a = b = c = d`)! -/
theorem main_characterization_strictly_positive {a b c d : F}
    (ha : fzero ≺ a) (hb : fzero ≺ b) (hc : fzero ≺ c) (hd : fzero ≺ d) :
    AllGKSHoldEven a b c d ↔ (a = b ∧ b = c ∧ c = d) := by
  have hnz : ¬ (a = fzero ∧ b = fzero ∧ c = fzero ∧ d = fzero) := fun h =>
    fne_of_lt ha h.1.symm
  rw [main_characterization_even_tori (fle_of_lt ha) (fle_of_lt hb) (fle_of_lt hc) (fle_of_lt hd) hnz]
  constructor
  · intro hS; unfold InSEven at hS
    rcases hS with ⟨_,h2,h3,h4⟩|⟨_,h2,_,_⟩|⟨h1,_,_,_⟩|⟨h1,_,_,_⟩|⟨h1,_,_,_⟩|⟨_,_,h3,_⟩|⟨h1,_,_,_⟩|⟨_,h2,_,_⟩|⟨_,h2,_,_⟩|⟨h1,_,_,_⟩|⟨h1,_,_,_⟩
    · exact ⟨h2, h3, h4⟩
    · exact absurd h2 (Ne.symm (fne_of_lt hb))
    · exact absurd h1 (Ne.symm (fne_of_lt ha))
    · exact absurd h1 (Ne.symm (fne_of_lt ha))
    · exact absurd h1 (Ne.symm (fne_of_lt ha))
    · exact absurd h3 (Ne.symm (fne_of_lt hc))
    · exact absurd h1 (Ne.symm (fne_of_lt ha))
    · exact absurd h2 (Ne.symm (fne_of_lt hb))
    · exact absurd h2 (Ne.symm (fne_of_lt hb))
    · exact absurd h1 (Ne.symm (fne_of_lt ha))
    · exact absurd h1 (Ne.symm (fne_of_lt ha))
  · intro ⟨h1, h2, h3⟩; left; exact ⟨ha, h1, h2, h3⟩

/-- **MAIN THEOREM 3 (Interior Six-Vertex Model `a, b, c > 0, d = 0`)**:
    For EVERY interior six-vertex weight tuple `(a, b, c, 0)` with `a, b, c > 0`,
    Björnberg–Lees Theorem 1.1 ALWAYS fails on some even torus `T_{2m, 2n}`! -/
theorem main_characterization_six_vertex {a b c : F}
    (ha : fzero ≺ a) (hb : fzero ≺ b) (hc : fzero ≺ c) :
    ¬ AllGKSHoldEven a b c fzero ∧ ExistsEvenSingleFail a b c fzero := by
  have hnz : ¬ (a = fzero ∧ b = fzero ∧ c = fzero ∧ (fzero : F) = fzero) := fun h =>
    fne_of_lt ha h.1.symm
  have hnotS : ¬ InSEven a b c fzero := by
    intro hS; unfold InSEven at hS
    rcases hS with ⟨_,h2,h3,h4⟩|⟨_,h2,_,_⟩|⟨h1,_,_,_⟩|⟨h1,_,_,_⟩|⟨_,_,_,h4⟩|⟨_,_,h3,_⟩|⟨h1,_,_,_⟩|⟨_,h2,_,_⟩|⟨_,h2,_,_⟩|⟨h1,_,_,_⟩|⟨h1,_,_,_⟩
    · exact fne_of_lt hc h4.symm
    · exact fne_of_lt hb h2.symm
    · exact fne_of_lt ha h1.symm
    · exact fne_of_lt ha h1.symm
    · exact fne_of_lt h4 rfl
    · exact fne_of_lt hc h3.symm
    · exact fne_of_lt ha h1.symm
    · exact fne_of_lt hb h2.symm
    · exact fne_of_lt hb h2.symm
    · exact fne_of_lt ha h1.symm
    · exact fne_of_lt ha h1.symm
  refine ⟨?_, exists_even_fail_of_not_inSEven (fle_of_lt ha) (fle_of_lt hb) (fle_of_lt hc) (fle_refl fzero) hnz hnotS⟩
  rw [main_characterization_even_tori (fle_of_lt ha) (fle_of_lt hb) (fle_of_lt hc) (fle_refl fzero) hnz]
  exact hnotS

end MasterClassification

/-! ## Section 7: Quantum Ardonne–Fendley–Fradkin / Generalized Toric-Code Ground-State Equivalence -/

section QuantumAFF
variable {F : Type} [AOF F]

/-- Diagonal projector `Q_C^P` on the computational basis `{|σ⟩ : σ ∈ Ω_8vx}`:
    `Q_C^P |σ⟩ = |σ⟩` if `inPairSetEvent P C σ = true`, else `0`.
    Matches Björnberg–Lees eqs. (1.7)–(1.9) for `Q^ε_C` (`P = (· == pairOf ε)`)
    and `Q^{ε,δ}_C` (`P = (fun p => p == pairOf ε || p == pairOf δ)`). -/
def diagProjPairSet {m n : Nat} (P : VertexPair → Bool) (C : Vertex m n → Bool)
    (σ : EdgeCfg m n) : F :=
  if inPairSetEvent P C σ then fone else fzero

/-- Unnormalized Born-rule expectation `⟨Ψ_{a,b,c,d} | O | Ψ_{a,b,c,d}⟩ · Z` for a diagonal
    operator `O` in the Ardonne–Fendley–Fradkin / Rokhsar–Kivelson ground state
    `|Ψ_{a,b,c,d}⟩ = Z^{-1/2} ∑_{σ ∈ Ω_8vx} √(W_{a,b,c,d}(σ)) |σ⟩`. -/
def affUnnormExpect (m n : Nat) (a b c d : F) (O : EdgeCfg m n → F) : F :=
  fsum (allEdgeCfgs m n) (fun σ => cfgWeight a b c d σ ⊠ O σ)

/-- Quantum ground-state covariance numerator `Z² (⟨Ψ| Q1 Q2 |Ψ⟩ - ⟨Ψ| Q1 |Ψ⟩⟨Ψ| Q2 |Ψ⟩)`. -/
def affCov (m n : Nat) (a b c d : F) (O1 O2 : EdgeCfg m n → F) : F :=
  affUnnormExpect m n a b c d (fun _ => fone) ⊠ affUnnormExpect m n a b c d (fun σ => O1 σ ⊠ O2 σ) ⊟
  affUnnormExpect m n a b c d O1 ⊠ affUnnormExpect m n a b c d O2

/-- **Exact Quantum-Classical Equivalence**: For EVERY finite torus `T_{m,n}`, EVERY `(a,b,c,d)`,
    EVERY pair-set predicate `P`, and EVERY `C1, C2 ⊆ V`, the quantum AFF ground-state covariance
    of diagonal projectors `Q^P_{C1}, Q^P_{C2}` equals the classical eight-vertex covariance
    `covPairSet m n a b c d P C1 C2` identically! -/
theorem aff_diagonal_equivalence (m n : Nat) (a b c d : F)
    (P : VertexPair → Bool) (C1 C2 : Vertex m n → Bool) :
    affCov m n a b c d (diagProjPairSet P C1) (diagProjPairSet P C2) =
    covPairSet m n a b c d P C1 C2 := by
  unfold affCov affUnnormExpect covPairSet
  have h1 : fsum (allEdgeCfgs m n) (fun σ => cfgWeight a b c d σ ⊠ fone) = ZPart m n a b c d := by
    unfold ZPart; exact fsum_congr (fun σ _ => fmul_one _)
  have hP : ∀ C, fsum (allEdgeCfgs m n) (fun σ => cfgWeight a b c d σ ⊠ diagProjPairSet P C σ) =
      ZPairSet m n a b c d P C := by
    intro C; unfold ZPairSet diagProjPairSet
    apply fsum_congr; intro σ _
    cases inPairSetEvent P C σ <;> simp [fmul_one, fmul_zero]
  have h12 : fsum (allEdgeCfgs m n) (fun σ => cfgWeight a b c d σ ⊠ (diagProjPairSet P C1 σ ⊠ diagProjPairSet P C2 σ)) =
      ZPairSet m n a b c d P (unionSet C1 C2) := by
    unfold ZPairSet diagProjPairSet
    apply fsum_congr; intro σ _
    rw [inPairSetEvent_union]
    cases inPairSetEvent P C1 σ <;> cases inPairSetEvent P C2 σ <;> simp [fmul_one, fmul_zero]
  rw [h1, hP C1, hP C2, h12]

/-- **Quantum AFF Ferromagnetic GKS Theorem**: On the full ferromagnetic cone `F_A`,
    `⟨Ψ| Q^P_{C1} Q^P_{C2} |Ψ⟩ ≥ ⟨Ψ| Q^P_{C1} |Ψ⟩⟨Ψ| Q^P_{C2} |Ψ⟩` on ALL finite tori `T_{m,n}`
    and ALL subsets `C1, C2 ⊆ V` for `P ∈ {{A}, {A,B}, {A,C}, {A,D}}`. -/
theorem quantum_aff_ferro_GKS (m n : Nat) {a b c d : F} (hF : InFerroA a b c d)
    {P : VertexPair → Bool} (hP : isPosPairSetA P) (C1 C2 : Vertex m n → Bool) :
    fzero ≼ affCov m n a b c d (diagProjPairSet P C1) (diagProjPairSet P C2) := by
  rw [aff_diagonal_equivalence]
  exact ferro_GKS_A m n hF hP C1 C2

/-- **Quantum AFF Complete Even-Torus Characterization**: Simultaneous GKS inequalities for all
    diagonal vertex-type projectors `Q^ε_C, Q^{ε,δ}_C` in the quantum ground state `|Ψ_{a,b,c,d}⟩`
    hold across all even tori iff `(a, b, c, d) ∈ S_even`! -/
theorem quantum_aff_characterization_even_tori {a b c d : F}
    (ha : fzero ≼ a) (hb : fzero ≼ b) (hc : fzero ≼ c) (hd : fzero ≼ d)
    (hnz : ¬ (a = fzero ∧ b = fzero ∧ c = fzero ∧ d = fzero)) :
    (∀ (m n : Nat), 0 < m → 0 < n →
      (∀ (η : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
        fzero ≼ affCov (2 * m) (2 * n) a b c d
          (diagProjPairSet (· == pairOf η) C1) (diagProjPairSet (· == pairOf η) C2)) ∧
      (∀ (η ν : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
        fzero ≼ affCov (2 * m) (2 * n) a b c d
          (diagProjPairSet (fun p => p == pairOf η || p == pairOf ν) C1)
          (diagProjPairSet (fun p => p == pairOf η || p == pairOf ν) C2))) ↔
    InSEven a b c d := by
  have heq : (∀ (m n : Nat), 0 < m → 0 < n →
      (∀ (η : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
        fzero ≼ affCov (2 * m) (2 * n) a b c d
          (diagProjPairSet (· == pairOf η) C1) (diagProjPairSet (· == pairOf η) C2)) ∧
      (∀ (η ν : VertexType8) (C1 C2 : Vertex (2 * m) (2 * n) → Bool),
        fzero ≼ affCov (2 * m) (2 * n) a b c d
          (diagProjPairSet (fun p => p == pairOf η || p == pairOf ν) C1)
          (diagProjPairSet (fun p => p == pairOf η || p == pairOf ν) C2))) ↔
      AllGKSHoldEven a b c d := by
    unfold AllGKSHoldEven
    constructor
    · intro h m n hm hn
      refine ⟨fun η C1 C2 => ?_, fun η ν C1 C2 => ?_⟩
      · rw [covSingle_eq_covPairSet, ← aff_diagonal_equivalence]; exact (h m n hm hn).1 η C1 C2
      · rw [covDouble_eq_covPairSet, ← aff_diagonal_equivalence]; exact (h m n hm hn).2 η ν C1 C2
    · intro h m n hm hn
      refine ⟨fun η C1 C2 => ?_, fun η ν C1 C2 => ?_⟩
      · rw [aff_diagonal_equivalence, ← covSingle_eq_covPairSet]; exact (h m n hm hn).1 η C1 C2
      · rw [aff_diagonal_equivalence, ← covDouble_eq_covPairSet]; exact (h m n hm hn).2 η ν C1 C2
  rw [heq]
  exact main_characterization_even_tori ha hb hc hd hnz

end QuantumAFF

/-! ## Section 8: Concrete `AOF RatCore` Witness (Proving `AOF` Is Non-Vacuously Inhabited) -/

section ConcreteRatAOF

structure RatPre where
  num : Int
  den : Int
  den_pos : 0 < den

def ratEq (x y : RatPre) : Prop := x.num * y.den = y.num * x.den

theorem ratEq_refl (x : RatPre) : ratEq x x := rfl
theorem ratEq_symm {x y : RatPre} (h : ratEq x y) : ratEq y x := h.symm
theorem ratEq_trans {x y z : RatPre} (h1 : ratEq x y) (h2 : ratEq y z) : ratEq x z := by
  unfold ratEq at h1 h2 ⊢
  have hmul : (x.num * z.den) * y.den = (z.num * x.den) * y.den := by
    calc (x.num * z.den) * y.den
        = (x.num * y.den) * z.den := by rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc]
      _ = (y.num * x.den) * z.den := by rw [h1]
      _ = (y.num * z.den) * x.den := by rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
      _ = (z.num * y.den) * x.den := by rw [h2]
      _ = (z.num * x.den) * y.den := by rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
  exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt y.den_pos) hmul

def ratSetoid : Setoid RatPre where
  r := ratEq
  iseqv := ⟨ratEq_refl, ratEq_symm, ratEq_trans⟩

/-- Pure-core exact rational field `ℚ` witnessing non-vacuity of `AOF`. -/
def RatCore : Type := Quotient ratSetoid

def ratMk (n d : Int) (hd : 0 < d) : RatCore := Quotient.mk ratSetoid ⟨n, d, hd⟩

def ratPreAdd (x y : RatPre) : RatPre :=
  ⟨x.num * y.den + y.num * x.den, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def ratPreNeg (x : RatPre) : RatPre := ⟨-x.num, x.den, x.den_pos⟩

def ratPreMul (x y : RatPre) : RatPre :=
  ⟨x.num * y.num, x.den * y.den, Int.mul_pos x.den_pos y.den_pos⟩

def ratPreInv (x : RatPre) : RatPre :=
  if h : 0 < x.num then ⟨x.den, x.num, h⟩
  else if h2 : x.num < 0 then ⟨-x.den, -x.num, by omega⟩
  else ⟨0, 1, by omega⟩

def ratPreLe (x y : RatPre) : Prop := x.num * y.den ≤ y.num * x.den

private theorem ratPreAdd_wd (x1 x2 y1 y2 : RatPre) (hx : ratEq x1 x2) (hy : ratEq y1 y2) :
    ratEq (ratPreAdd x1 y1) (ratPreAdd x2 y2) := by
  unfold ratEq at hx hy ⊢; unfold ratPreAdd; dsimp only
  calc (x1.num * y1.den + y1.num * x1.den) * (x2.den * y2.den)
      = (x1.num * x2.den) * (y1.den * y2.den) + (y1.num * y2.den) * (x1.den * x2.den) := by
        rw [Int.add_mul]; congr 1
        · rw [Int.mul_assoc, ← Int.mul_assoc y1.den x2.den y2.den, Int.mul_comm y1.den x2.den,
              Int.mul_assoc x2.den y1.den y2.den, ← Int.mul_assoc]
        · rw [Int.mul_assoc, ← Int.mul_assoc x1.den x2.den y2.den, Int.mul_comm (x1.den * x2.den) y2.den,
              ← Int.mul_assoc]
    _ = (x2.num * x1.den) * (y1.den * y2.den) + (y2.num * y1.den) * (x1.den * x2.den) := by rw [hx, hy]
    _ = (x2.num * y2.den + y2.num * x2.den) * (x1.den * y1.den) := by
        rw [Int.add_mul]; congr 1
        · rw [Int.mul_assoc, Int.mul_comm y1.den y2.den, ← Int.mul_assoc x1.den y2.den y1.den,
              Int.mul_comm x1.den y2.den, Int.mul_assoc y2.den x1.den y1.den, ← Int.mul_assoc]
        · rw [Int.mul_assoc, Int.mul_comm x1.den x2.den, ← Int.mul_assoc y1.den x2.den x1.den,
              Int.mul_comm y1.den x2.den, Int.mul_assoc x2.den y1.den x1.den, Int.mul_comm y1.den x1.den, ← Int.mul_assoc]

private theorem ratPreNeg_wd (x1 x2 : RatPre) (hx : ratEq x1 x2) :
    ratEq (ratPreNeg x1) (ratPreNeg x2) := by
  unfold ratEq at hx ⊢; unfold ratPreNeg; dsimp only; rw [Int.neg_mul, Int.neg_mul, hx]

private theorem ratPreMul_wd (x1 x2 y1 y2 : RatPre) (hx : ratEq x1 x2) (hy : ratEq y1 y2) :
    ratEq (ratPreMul x1 y1) (ratPreMul x2 y2) := by
  unfold ratEq at hx hy ⊢; unfold ratPreMul; dsimp only
  calc (x1.num * y1.num) * (x2.den * y2.den)
      = (x1.num * x2.den) * (y1.num * y2.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc y1.num x2.den y2.den, Int.mul_comm y1.num x2.den,
            Int.mul_assoc x2.den y1.num y2.den, ← Int.mul_assoc]
    _ = (x2.num * x1.den) * (y2.num * y1.den) := by rw [hx, hy]
    _ = (x2.num * y2.num) * (x1.den * y1.den) := by
        rw [Int.mul_assoc, ← Int.mul_assoc x1.den y2.num y1.den, Int.mul_comm x1.den y2.num,
            Int.mul_assoc y2.num x1.den y1.den, ← Int.mul_assoc]

private theorem ratPreInv_wd (x1 x2 : RatPre) (hx : ratEq x1 x2) :
    ratEq (ratPreInv x1) (ratPreInv x2) := by
  unfold ratEq at hx ⊢; unfold ratPreInv
  have hd1 := x1.den_pos; have hd2 := x2.den_pos
  by_cases h1 : 0 < x1.num
  · have h2 : 0 < x2.num := by
      have hp : 0 < x2.num * x1.den := hx ▸ Int.mul_pos h1 hd2
      by_cases hle : x2.num ≤ 0
      · have := Int.mul_nonpos_of_nonpos_of_nonneg hle (Int.le_of_lt hd1); omega
      · omega
    simp only [h1, h2, dite_true]; rw [Int.mul_comm x1.den, Int.mul_comm x2.den, hx]
  · by_cases h1n : x1.num < 0
    · have h2 : ¬ (0 < x2.num) := by
        intro h2p; have hp : 0 < x1.num * x2.den := hx.symm ▸ Int.mul_pos h2p hd1
        have := Int.mul_nonpos_of_nonpos_of_nonneg (Int.le_of_lt h1n) (Int.le_of_lt hd2); omega
      have h2n : x2.num < 0 := by
        have hn : x2.num * x1.den < 0 := hx ▸ Int.mul_neg_of_neg_of_pos h1n hd2
        by_cases hge : 0 ≤ x2.num
        · have := Int.mul_nonneg hge (Int.le_of_lt hd1); omega
        · omega
      simp only [h1, h1n, h2, h2n, dite_false, dite_true]
      rw [Int.neg_mul, Int.mul_neg, Int.neg_neg, Int.neg_mul, Int.mul_neg, Int.neg_neg,
          Int.mul_comm x1.den, Int.mul_comm x2.den, hx]
    · have h1z : x1.num = 0 := by omega
      have h2z : x2.num = 0 := by
        rw [h1z, Int.zero_mul] at hx
        exact Int.eq_of_mul_eq_mul_right (Int.ne_of_gt hd1) (by rw [Int.zero_mul]; exact hx.symm)
      have h2 : ¬ (0 < x2.num) := by omega
      have h2n : ¬ (x2.num < 0) := by omega
      simp only [h1, h1n, h2, h2n, dite_false]

private theorem ratPreLe_wd (x1 y1 x2 y2 : RatPre) (hx : ratEq x1 x2) (hy : ratEq y1 y2) :
    ratPreLe x1 y1 = ratPreLe x2 y2 := by
  apply propext; unfold ratEq at hx hy; unfold ratPreLe
  have hd1 := x1.den_pos; have hd2 := x2.den_pos; have he1 := y1.den_pos; have he2 := y2.den_pos
  have hiff : ∀ a b c : Int, 0 < c → (a ≤ b ↔ a * c ≤ b * c) := fun a b c hc =>
    ⟨fun h => Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt hc),
     fun h => by
       cases Int.le_total a b with
       | inl hle => exact hle
       | inr hge =>
         cases Classical.em (a = b) with
         | inl heq => subst heq; exact Int.le_refl _
         | inr hne =>
           have hlt : b < a := by omega
           have hmul : b * c < a * c := Int.mul_lt_mul_of_pos_right hlt hc
           omega⟩
  rw [hiff _ _ (x2.den * y2.den) (Int.mul_pos hd2 he2),
      hiff (x2.num * y2.den) (y2.num * x2.den) (x1.den * y1.den) (Int.mul_pos hd1 he1)]
  have eL : x1.num * y1.den * (x2.den * y2.den) = x2.num * y2.den * (x1.den * y1.den) := by
    calc x1.num * y1.den * (x2.den * y2.den)
        = (x1.num * x2.den) * (y1.den * y2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc y1.den x2.den y2.den, Int.mul_comm y1.den x2.den,
              Int.mul_assoc x2.den y1.den y2.den, ← Int.mul_assoc]
      _ = (x2.num * x1.den) * (y1.den * y2.den) := by rw [hx]
      _ = x2.num * y2.den * (x1.den * y1.den) := by
          rw [Int.mul_assoc, Int.mul_comm y1.den y2.den, ← Int.mul_assoc x1.den y2.den y1.den,
              Int.mul_comm x1.den y2.den, Int.mul_assoc y2.den x1.den y1.den, ← Int.mul_assoc]
  have eR : y1.num * x1.den * (x2.den * y2.den) = y2.num * x2.den * (x1.den * y1.den) := by
    calc y1.num * x1.den * (x2.den * y2.den)
        = (y1.num * y2.den) * (x1.den * x2.den) := by
          rw [Int.mul_assoc, ← Int.mul_assoc x1.den x2.den y2.den, Int.mul_comm (x1.den * x2.den) y2.den,
              ← Int.mul_assoc]
      _ = (y2.num * y1.den) * (x1.den * x2.den) := by rw [hy]
      _ = y2.num * x2.den * (x1.den * y1.den) := by
          rw [Int.mul_assoc, Int.mul_comm x1.den x2.den, ← Int.mul_assoc y1.den x2.den x1.den,
              Int.mul_comm y1.den x2.den, Int.mul_assoc x2.den y1.den x1.den, Int.mul_comm y1.den x1.den, ← Int.mul_assoc]
  rw [eL, eR]

def ratAdd : RatCore → RatCore → RatCore :=
  Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratPreAdd x y))
    (fun x1 y1 x2 y2 hx hy => Quotient.sound (ratPreAdd_wd x1 x2 y1 y2 hx hy))

def ratNeg : RatCore → RatCore :=
  Quotient.lift (fun x => Quotient.mk ratSetoid (ratPreNeg x))
    (fun x1 x2 hx => Quotient.sound (ratPreNeg_wd x1 x2 hx))

def ratMul : RatCore → RatCore → RatCore :=
  Quotient.lift₂ (fun x y => Quotient.mk ratSetoid (ratPreMul x y))
    (fun x1 y1 x2 y2 hx hy => Quotient.sound (ratPreMul_wd x1 x2 y1 y2 hx hy))

def ratInv : RatCore → RatCore :=
  Quotient.lift (fun x => Quotient.mk ratSetoid (ratPreInv x))
    (fun x1 x2 hx => Quotient.sound (ratPreInv_wd x1 x2 hx))

def ratLe : RatCore → RatCore → Prop :=
  Quotient.lift₂ ratPreLe ratPreLe_wd

def ratLt (a b : RatCore) : Prop := ratLe a b ∧ ¬ ratLe b a

/-- Exact `AOF RatCore` instance proving that every universal theorem over `[AOF F]`
    applies concretely to the rational field `ℚ` with zero external imports! -/
instance : AOF RatCore where
  zero := ratMk 0 1 (by omega)
  one  := ratMk 1 1 (by omega)
  add  := ratAdd
  neg  := ratNeg
  mul  := ratMul
  inv  := ratInv
  le   := ratLe
  lt   := ratLt
  add_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change ratEq (ratPreAdd (ratPreAdd x y) z) (ratPreAdd x (ratPreAdd y z))
    unfold ratEq ratPreAdd; dsimp only
    simp only [Int.add_mul, Int.mul_assoc, Int.add_assoc]
    congr 1
    congr 1
    · rw [Int.mul_left_comm x.den z.den]
    · rw [Int.mul_left_comm x.den y.den])
  add_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change ratEq (ratPreAdd x y) (ratPreAdd y x)
    unfold ratEq ratPreAdd; dsimp only
    rw [Int.add_comm (x.num * y.den), Int.mul_comm x.den y.den])
  zero_add := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change ratEq (ratPreAdd ⟨0, 1, by omega⟩ x) x
    unfold ratEq ratPreAdd; dsimp only; simp)
  add_left_neg := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change ratEq (ratPreAdd (ratPreNeg x) x) ⟨0, 1, by omega⟩
    unfold ratEq ratPreAdd ratPreNeg; dsimp only
    rw [Int.neg_mul, Int.add_left_neg]; simp)
  mul_assoc := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change ratEq (ratPreMul (ratPreMul x y) z) (ratPreMul x (ratPreMul y z))
    unfold ratEq ratPreMul; dsimp only; simp [Int.mul_assoc])
  mul_comm := fun a b => Quotient.inductionOn₂ a b fun x y => Quotient.sound (by
    change ratEq (ratPreMul x y) (ratPreMul y x)
    unfold ratEq ratPreMul; dsimp only; rw [Int.mul_comm x.num y.num, Int.mul_comm x.den y.den])
  one_mul := fun a => Quotient.inductionOn a fun x => Quotient.sound (by
    change ratEq (ratPreMul ⟨1, 1, by omega⟩ x) x
    unfold ratEq ratPreMul; dsimp only; simp)
  left_distrib := fun a b c => Quotient.inductionOn₃ a b c fun x y z => Quotient.sound (by
    change ratEq (ratPreMul x (ratPreAdd y z)) (ratPreAdd (ratPreMul x y) (ratPreMul x z))
    unfold ratEq ratPreAdd ratPreMul; dsimp only
    simp only [Int.add_mul, Int.mul_add]
    congr 1
    · generalize x.num = xn; generalize y.num = yn; generalize x.den = xd; generalize y.den = yd; generalize z.den = zd
      have hL : xn * (yn * zd) * (xd * yd * (xd * zd)) =
          (xn * yn) * (zd * (xd * yd * (xd * zd))) := by
        rw [← Int.mul_assoc xn yn zd, Int.mul_assoc (xn * yn) zd]
      have hR : xn * yn * (xd * zd) * (xd * (yd * zd)) =
          (xn * yn) * ((xd * zd) * (xd * (yd * zd))) := Int.mul_assoc _ _ _
      rw [hL, hR]; apply congrArg (fun t => (xn * yn) * t)
      calc zd * (xd * yd * (xd * zd))
          = (xd * zd) * (zd * (xd * yd)) := by
            rw [Int.mul_comm (xd * yd) (xd * zd), ← Int.mul_assoc zd (xd * zd) (xd * yd),
                Int.mul_comm zd (xd * zd), Int.mul_assoc (xd * zd) zd (xd * yd)]
        _ = (xd * zd) * (xd * (yd * zd)) := by
            apply congrArg (fun t => (xd * zd) * t)
            rw [Int.mul_comm zd (xd * yd), Int.mul_assoc xd yd zd]
    · generalize x.num = xn; generalize z.num = zn; generalize x.den = xd; generalize y.den = yd; generalize z.den = zd
      have hL : xn * (zn * yd) * (xd * yd * (xd * zd)) =
          (xn * zn) * (yd * (xd * yd * (xd * zd))) := by
        rw [← Int.mul_assoc xn zn yd, Int.mul_assoc (xn * zn) yd]
      have hR : xn * zn * (xd * yd) * (xd * (yd * zd)) =
          (xn * zn) * ((xd * yd) * (xd * (yd * zd))) := Int.mul_assoc _ _ _
      rw [hL, hR]; apply congrArg (fun t => (xn * zn) * t)
      calc yd * (xd * yd * (xd * zd))
          = (xd * yd) * (yd * (xd * zd)) := by
            rw [← Int.mul_assoc yd (xd * yd) (xd * zd), Int.mul_comm yd (xd * yd),
                Int.mul_assoc (xd * yd) yd (xd * zd)]
        _ = (xd * yd) * (xd * (yd * zd)) := by
            apply congrArg (fun t => (xd * yd) * t)
            rw [← Int.mul_assoc yd xd zd, Int.mul_comm yd xd, Int.mul_assoc xd yd zd])
  mul_inv_cancel := fun a ha => Quotient.inductionOn a (fun x hx => Quotient.sound (by
    have hnz : x.num ≠ 0 := by
      intro h0; apply hx; apply Quotient.sound
      change ratEq x ⟨0, 1, by omega⟩; unfold ratEq; dsimp only; rw [h0]; simp
    change ratEq (ratPreMul x (ratPreInv x)) ⟨1, 1, by omega⟩
    unfold ratEq ratPreMul ratPreInv; dsimp only
    by_cases hp : 0 < x.num
    · simp only [hp, dite_true]; rw [Int.mul_one, Int.one_mul, Int.mul_comm]
    · have hn : x.num < 0 := by omega
      simp only [hp, hn, dite_false, dite_true]
      rw [Int.mul_neg, Int.mul_neg, Int.mul_one, Int.one_mul, Int.mul_comm])) ha
  zero_ne_one := fun h => by
    have hq : ratEq ⟨0, 1, by omega⟩ ⟨1, 1, by omega⟩ := Quotient.exact h
    unfold ratEq at hq; dsimp only at hq; omega
  le_refl := fun a => Quotient.inductionOn a fun x => Int.le_refl _
  le_trans := fun a b c => Quotient.inductionOn₃ a b c fun x y z h1 h2 => by
    change ratPreLe x y at h1; change ratPreLe y z at h2; change ratPreLe x z
    unfold ratPreLe at h1 h2 ⊢
    have hmul : (x.num * z.den) * y.den ≤ (z.num * x.den) * y.den := by
      have m1 := Int.mul_le_mul_of_nonneg_right h1 (Int.le_of_lt z.den_pos)
      have m2 := Int.mul_le_mul_of_nonneg_right h2 (Int.le_of_lt x.den_pos)
      have e1 : x.num * y.den * z.den = x.num * z.den * y.den := by
        rw [Int.mul_assoc, Int.mul_comm y.den z.den, ← Int.mul_assoc]
      have e2 : y.num * x.den * z.den = y.num * z.den * x.den := by
        rw [Int.mul_assoc, Int.mul_comm x.den z.den, ← Int.mul_assoc]
      have e3 : z.num * y.den * x.den = z.num * x.den * y.den := by
        rw [Int.mul_assoc, Int.mul_comm y.den x.den, ← Int.mul_assoc]
      rw [e1, e2] at m1; rw [e3] at m2; exact Int.le_trans m1 m2
    cases Int.le_total (x.num * z.den) (z.num * x.den) with
    | inl h => exact h
    | inr hge =>
      cases Classical.em (x.num * z.den = z.num * x.den) with
      | inl heq => rw [heq]; exact Int.le_refl _
      | inr hne =>
        have := Int.mul_lt_mul_of_pos_right (show z.num * x.den < x.num * z.den by omega) y.den_pos
        omega
  le_antisymm := fun a b => Quotient.inductionOn₂ a b fun x y h1 h2 => Quotient.sound (by
    change ratPreLe x y at h1; change ratPreLe y x at h2; change ratEq x y
    unfold ratPreLe at h1 h2; unfold ratEq; omega)
  le_total := fun a b => Quotient.inductionOn₂ a b fun x y => Int.le_total _ _
  lt_iff_le_not_le := fun _ _ => Iff.rfl
  add_le_add_left := fun a b c => Quotient.inductionOn₃ a b c fun x y z h => by
    change ratPreLe x y at h; change ratPreLe (ratPreAdd z x) (ratPreAdd z y)
    unfold ratPreLe at h ⊢; unfold ratPreAdd; dsimp only
    have h1 := Int.mul_le_mul_of_nonneg_right h (Int.le_of_lt (Int.mul_pos z.den_pos z.den_pos))
    rw [Int.add_mul, Int.add_mul]
    have e0 : z.num * x.den * (z.den * y.den) = z.num * y.den * (z.den * x.den) := by
      rw [Int.mul_assoc, ← Int.mul_assoc x.den z.den y.den, Int.mul_comm x.den z.den,
          Int.mul_assoc z.den x.den y.den, Int.mul_comm x.den y.den,
          ← Int.mul_assoc z.den y.den x.den, Int.mul_comm z.den y.den,
          Int.mul_assoc y.den z.den x.den, ← Int.mul_assoc]
    have eL : x.num * z.den * (z.den * y.den) = x.num * y.den * (z.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_comm z.den y.den, ← Int.mul_assoc z.den y.den z.den,
          Int.mul_comm z.den y.den, Int.mul_assoc y.den z.den z.den, ← Int.mul_assoc]
    have eR : y.num * z.den * (z.den * x.den) = y.num * x.den * (z.den * z.den) := by
      rw [Int.mul_assoc, Int.mul_comm z.den x.den, ← Int.mul_assoc z.den x.den z.den,
          Int.mul_comm z.den x.den, Int.mul_assoc x.den z.den z.den, ← Int.mul_assoc]
    rw [e0, eL, eR]; exact Int.add_le_add_left h1 _
  mul_nonneg := fun a b => Quotient.inductionOn₂ a b fun x y hx hy => by
    change ratPreLe ⟨0, 1, by omega⟩ x at hx
    change ratPreLe ⟨0, 1, by omega⟩ y at hy
    change ratPreLe ⟨0, 1, by omega⟩ (ratPreMul x y)
    unfold ratPreLe at hx hy ⊢; unfold ratPreMul; dsimp only at hx hy ⊢
    simp only [Int.zero_mul, Int.mul_one] at hx hy ⊢
    exact Int.mul_nonneg hx hy
  archimedean := fun a => Quotient.inductionOn a fun x => by
    let N : Nat := Int.natAbs x.num + 1
    refine ⟨N, ?_⟩
    have hgo : ∀ k : Nat,
        (Nat.rec (ratMk 0 1 (by omega)) (fun _ acc => ratAdd acc (ratMk 1 1 (by omega))) k : RatCore) =
        ratMk (k : Int) 1 (by omega) := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        dsimp only; rw [ih]; apply Quotient.sound
        change ratEq (ratPreAdd ⟨(k : Int), 1, by omega⟩ ⟨1, 1, by omega⟩) ⟨((k + 1 : Nat) : Int), 1, by omega⟩
        unfold ratEq ratPreAdd; dsimp only; omega
    rw [hgo N]
    change ratPreLe x ⟨(N : Int), 1, by omega⟩ ∧ ¬ ratPreLe ⟨(N : Int), 1, by omega⟩ x
    unfold ratPreLe; dsimp only
    have hd := x.den_pos
    have h1 : x.num < (N : Int) := by omega
    have h2 : (N : Int) * 1 ≤ (N : Int) * x.den := Int.mul_le_mul_of_nonneg_left (by omega) (by omega)
    constructor <;> omega

end ConcreteRatAOF


end EightVertexGKS
