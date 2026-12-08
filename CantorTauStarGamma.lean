/-
  Refutation of the Cantor space tau*-to-gamma covering property under CH.

  Resolves Problem 7.7 (Section 7.2, line 955 of arXiv:math/0609601v5) from
  Boaz Tsaban, "Selection Principles and special sets of reals: Open problems":
    "Does 2^N satisfy (T* choose Gamma)?"

  Main result:
    Assuming the Continuum Hypothesis (CH), the Cantor space 2^N does NOT
    satisfy the selection principle (T* choose Gamma); that is, there exists a
    countable open tau*-cover of 2^N that contains no gamma-subcover.

  Self-contained pure Lean 4 (Init-only, zero external imports).
-/

namespace CantorTauStarGamma

attribute [local instance] Classical.propDecidable

/-- The Cantor space 2^N = (Nat -> Bool). -/
abbrev Cantor := Nat → Bool

/-- Product topology on 2^N: a set is open iff every point has a cylinder neighborhood inside it. -/
def IsOpen (U : Cantor → Prop) : Prop :=
  ∀ x : Cantor, U x → ∃ n : Nat, ∀ y : Cantor, (∀ i < n, y i = x i) → U y

/-- A subset of Nat is infinite iff it is unbounded. -/
def IsInfinite (A : Nat → Prop) : Prop :=
  ∀ N : Nat, ∃ n : Nat, n ≥ N ∧ A n

/-- Almost-inclusion A ⊆* B: A \ B is finite. -/
def AlmostSubset (A B : Nat → Prop) : Prop :=
  ∃ N : Nat, ∀ n : Nat, n ≥ N → A n → B n

/-- Linear refinability of a family Y of infinite subsets of Nat under ⊆*. -/
def LinearlyRefinable (Y : (Nat → Prop) → Prop) : Prop :=
  ∃ refine : (Nat → Prop) → (Nat → Prop),
    (∀ y, Y y → IsInfinite (refine y) ∧ ∀ n, refine y n → y n) ∧
    (∀ y₁ y₂, Y y₁ → Y y₂ →
      AlmostSubset (refine y₁) (refine y₂) ∨ AlmostSubset (refine y₂) (refine y₁))

/-- A countable nontrivial open cover of 2^N (enumerated without repetition). -/
def IsNontrivialOpenCover (U : Nat → Cantor → Prop) : Prop :=
  (∀ n, IsOpen (U n)) ∧
  (∀ n, ∃ x : Cantor, ¬ U n x) ∧
  (∀ m n, U m = U n → m = n) ∧
  (∀ x : Cantor, ∃ n, U n x)

/-- A countable open large cover of 2^N: every point lies in infinitely many members. -/
def IsLargeCover (U : Nat → Cantor → Prop) : Prop :=
  IsNontrivialOpenCover U ∧ ∀ x : Cantor, IsInfinite (fun n => U n x)

/-- A countable open tau*-cover of 2^N. -/
def IsTauStarCover (U : Nat → Cantor → Prop) : Prop :=
  IsLargeCover U ∧ LinearlyRefinable (fun y => ∃ x : Cantor, y = fun n => U n x)

/-- Existence of a gamma-subcover of an enumerated cover U. -/
def HasGammaSubcover (U : Nat → Cantor → Prop) : Prop :=
  ∃ S : Nat → Prop, IsInfinite S ∧ ∀ x : Cantor, ∃ N : Nat, ∀ n, n ≥ N → S n → U n x

/-- The property (T* choose Gamma) for the Cantor space 2^N. -/
def CantorSatisfiesTauStarGamma : Prop :=
  ∀ U : Nat → Cantor → Prop, IsTauStarCover U → HasGammaSubcover U

/-- The Continuum Hypothesis: 2^N has a strict well-ordering with countable proper initial segments. -/
def ContinuumHypothesis : Prop :=
  ∃ lt : Cantor → Cantor → Prop,
    WellFounded lt ∧
    (∀ x y, lt x y ∨ x = y ∨ lt y x) ∧
    (∀ x y z, lt x y → lt y z → lt x z) ∧
    (∀ x, ¬ lt x x) ∧
    (∀ x, ∃ f : Nat → Cantor, ∀ y, lt y x → ∃ n : Nat, f n = y)

/-! ### Section 1: Minimal-witness search and basic helper lemmas -/

/-- Least natural number satisfying `P`, given `∃ n, P n`. -/
theorem exists_least {P : Nat → Prop} (h : ∃ n, P n) :
    ∃ m, P m ∧ ∀ k < m, ¬ P k := by
  obtain ⟨n, hn⟩ := h
  have aux : ∀ bound : Nat, ∀ m ≤ bound, P m → ∃ r, P r ∧ ∀ k < r, ¬ P k := by
    intro bound
    induction bound with
    | zero =>
      intro m hm hpm
      have hm0 : m = 0 := by omega
      subst hm0
      exact ⟨0, hpm, fun k hk => by omega⟩
    | succ bound ih =>
      intro m hm hpm
      by_cases hprev : ∃ k ≤ bound, P k
      · obtain ⟨k, hkb, hpk⟩ := hprev
        exact ih k hkb hpk
      · refine ⟨m, hpm, fun k hk hpk => hprev ⟨k, by omega, hpk⟩⟩
  exact aux n n (Nat.le_refl n) hn

noncomputable def natFind {P : Nat → Prop} (h : ∃ n, P n) : Nat :=
  Classical.choose (exists_least h)

theorem natFind_spec {P : Nat → Prop} (h : ∃ n, P n) : P (natFind h) :=
  (Classical.choose_spec (exists_least h)).1

theorem natFind_min {P : Nat → Prop} (h : ∃ n, P n) {k : Nat} (hk : P k) : natFind h ≤ k := by
  apply Classical.byContradiction
  intro hgt
  simp only [natFind] at hgt
  exact (Classical.choose_spec (exists_least h)).2 k (by omega) hk

theorem pow2_pos (d : Nat) : 0 < 2 ^ d := by
  induction d with
  | zero => exact Nat.zero_lt_one
  | succ d ih =>
    rw [Nat.pow_succ]
    omega

theorem pow2_injective {a b : Nat} (h : 2 ^ a = 2 ^ b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hab =>
    have hlt : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by omega) hab
    omega
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hba =>
      have hlt : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by omega) hba
      omega

/-- Prefix index of `x : Cantor` at depth `d`: binary value of `(x 0, ..., x (d-1))`. -/
def prefixIdx : Nat → Cantor → Nat
  | 0, _ => 0
  | d + 1, x => prefixIdx d x + (if x d then 2 ^ d else 0)

theorem prefixIdx_lt (d : Nat) (x : Cantor) : prefixIdx d x < 2 ^ d := by
  induction d with
  | zero => simp [prefixIdx]
  | succ d ih =>
    simp only [prefixIdx, Nat.pow_succ]
    cases x d <;> simp <;> omega

theorem prefixIdx_eq_of_prefix {d : Nat} {x y : Cantor}
    (h : ∀ i < d, x i = y i) : prefixIdx d x = prefixIdx d y := by
  induction d with
  | zero => rfl
  | succ d ih =>
    simp only [prefixIdx]
    have h1 : prefixIdx d x = prefixIdx d y := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h2 : x d = y d := h d (Nat.lt_succ_self d)
    rw [h1, h2]

/-- Construct a point in `Cantor` whose `d`-prefix has index `k` (for `k < 2^d`). -/
def pointOfIdx (k : Nat) : Cantor :=
  fun i => (k / 2 ^ i) % 2 == 1

theorem prefixIdx_pointOfIdx (d k : Nat) (hk : k < 2 ^ d) :
    prefixIdx d (pointOfIdx k) = k := by
  induction d generalizing k with
  | zero =>
    simp only [prefixIdx, Nat.pow_zero] at hk ⊢
    omega
  | succ d ih =>
    simp only [prefixIdx]
    have hmod : k % 2 ^ d < 2 ^ d := Nat.mod_lt k (pow2_pos d)
    have hpre : prefixIdx d (pointOfIdx k) = prefixIdx d (pointOfIdx (k % 2 ^ d)) := by
      apply prefixIdx_eq_of_prefix
      intro i hi
      simp only [pointOfIdx]
      have hdiv : (k % 2 ^ d) / 2 ^ i % 2 = (k / 2 ^ i) % 2 := by
        have hd : d = i + (d - i) := by omega
        have hpow : 2 ^ d = 2 ^ i * 2 ^ (d - i) := by
          conv => lhs; rw [hd]
          exact Nat.pow_add 2 i (d - i)
        have hpos : 0 < 2 ^ i := pow2_pos i
        have h2 : 2 ∣ 2 ^ (d - i) := by
          have hsub : d - i = (d - i - 1) + 1 := by omega
          rw [hsub, Nat.pow_succ]
          exact Nat.dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := h2
        have hrem : k = 2 ^ d * (k / 2 ^ d) + k % 2 ^ d := (Nat.div_add_mod k (2 ^ d)).symm
        have hdiv_eq : k / 2 ^ i = 2 ^ (d - i) * (k / 2 ^ d) + (k % 2 ^ d) / 2 ^ i := by
          have hstep : k = 2 ^ i * (2 ^ (d - i) * (k / 2 ^ d)) + k % 2 ^ d := by
            rw [← Nat.mul_assoc, ← hpow]
            exact hrem
          conv => lhs; rw [hstep]
          rw [Nat.mul_add_div hpos]
        rw [hdiv_eq, hq, Nat.mul_assoc, Nat.mul_add_mod]
      rw [hdiv]
    rw [hpre, ih (k % 2 ^ d) hmod]
    have hq_lt : k / 2 ^ d < 2 := by
      rw [Nat.pow_succ] at hk
      exact Nat.div_lt_of_lt_mul (by omega)
    have hbit : pointOfIdx k d = (k / 2 ^ d == 1) := by
      simp only [pointOfIdx]
      rw [Nat.mod_eq_of_lt hq_lt]
    rw [hbit]
    have hdivmod := Nat.div_add_mod k (2 ^ d)
    cases hq : k / 2 ^ d with
    | zero =>
      simp only [Nat.zero_ne_one, beq_iff_eq, ↓reduceIte, Nat.add_zero]
      rw [hq] at hdivmod
      omega
    | succ q' =>
      have hq'0 : q' = 0 := by omega
      subst hq'0
      simp only [beq_self_eq_true, ↓reduceIte]
      rw [hq] at hdivmod
      omega

/-- Count of `true` entries in a `List Bool`. -/
def countTrue : List Bool → Nat
  | [] => 0
  | true :: xs => countTrue xs + 1
  | false :: xs => countTrue xs

/-- Safe indexing into `List Bool` with default `false`. -/
def getBool (v : List Bool) (k : Nat) : Bool :=
  v.getD k false

theorem list_bool_ext {v₁ v₂ : List Bool} (hlen : v₁.length = v₂.length)
    (hget : ∀ k < v₁.length, getBool v₁ k = getBool v₂ k) : v₁ = v₂ := by
  induction v₁ generalizing v₂ with
  | nil =>
    cases v₂ with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons b₁ t₁ ih =>
    cases v₂ with
    | nil => simp at hlen
    | cons b₂ t₂ =>
      simp only [List.length_cons] at hlen
      have hb : b₁ = b₂ := by
        have h0 := hget 0 (Nat.zero_lt_succ _)
        simpa [getBool] using h0
      have ht : t₁ = t₂ := by
        apply ih (by omega)
        intro k hk
        have hk' := hget (k + 1) (Nat.succ_lt_succ hk)
        simpa [getBool] using hk'
      rw [hb, ht]

/-- Injective encoding of `List Bool` into `Nat` with a leading 1 bit. -/
def encodeBools : List Bool → Nat
  | [] => 1
  | b :: xs => 2 * encodeBools xs + (if b then 1 else 0)

theorem encodeBools_pos (v : List Bool) : 0 < encodeBools v := by
  induction v with
  | nil => exact Nat.zero_lt_one
  | cons b xs ih =>
    simp only [encodeBools]
    cases b <;> simp <;> omega

theorem encodeBools_ge_pow (v : List Bool) : 2 ^ v.length ≤ encodeBools v := by
  induction v with
  | nil => simp [encodeBools]
  | cons b xs ih =>
    simp only [encodeBools, List.length_cons, Nat.pow_succ]
    cases b <;> simp <;> omega

theorem encodeBools_injective {v₁ v₂ : List Bool}
    (h : encodeBools v₁ = encodeBools v₂) : v₁ = v₂ := by
  induction v₁ generalizing v₂ with
  | nil =>
    cases v₂ with
    | nil => rfl
    | cons b₂ t₂ =>
      have hp := encodeBools_pos t₂
      simp only [encodeBools] at h
      cases b₂
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; omega
      · simp only [↓reduceIte] at h; omega
  | cons b₁ t₁ ih =>
    cases v₂ with
    | nil =>
      have hp := encodeBools_pos t₁
      simp only [encodeBools] at h
      cases b₁
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; omega
      · simp only [↓reduceIte] at h; omega
    | cons b₂ t₂ =>
      simp only [encodeBools] at h
      have hb : b₁ = b₂ := by
        cases b₁ <;> cases b₂
        · rfl
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; omega
        · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero] at h; omega
        · rfl
      subst hb
      have ht : encodeBools t₁ = encodeBools t₂ := by
        cases b₁ <;> simp at h <;> omega
      rw [ih ht]

/-! ### Section 2: Canonical clopen sets of dyadic measure <= 1/2 -/

/-- A canonical code for a clopen subset of 2^N of minimal depth d >= 1 and measure <= 1/2. -/
structure ClopenCode where
  d : Nat
  v : List Bool
  hd : d ≥ 1
  hlen : v.length = 2 ^ d
  hmeas : 2 * countTrue v ≤ 2 ^ d
  hmin : ∃ k < 2 ^ (d - 1), getBool v k ≠ getBool v (k + 2 ^ (d - 1))

theorem ClopenCode.ext {c₁ c₂ : ClopenCode} (hv : c₁.v = c₂.v) : c₁ = c₂ := by
  cases c₁ with
  | mk d₁ v₁ hd₁ hlen₁ hmeas₁ hmin₁ =>
    cases c₂ with
    | mk d₂ v₂ hd₂ hlen₂ hmeas₂ hmin₂ =>
      simp only at hv
      subst hv
      have hd_eq : d₁ = d₂ := pow2_injective (hlen₁.symm.trans hlen₂)
      subst hd_eq
      rfl

/-- Evaluation of a `ClopenCode` as a subset of `Cantor`. -/
def evalClopen (c : ClopenCode) (x : Cantor) : Prop :=
  getBool c.v (prefixIdx c.d x) = true

theorem evalClopen_isOpen (c : ClopenCode) : IsOpen (evalClopen c) := by
  intro x hx
  refine ⟨c.d, fun y hy => ?_⟩
  simp only [evalClopen] at hx ⊢
  rw [prefixIdx_eq_of_prefix hy]
  exact hx

theorem evalClopen_depends (c : ClopenCode) {x y : Cantor}
    (h : ∀ i < c.d, x i = y i) : evalClopen c x ↔ evalClopen c y := by
  simp only [evalClopen, prefixIdx_eq_of_prefix h]

theorem evalClopen_nontrivial (c : ClopenCode) : ∃ x : Cantor, ¬ evalClopen c x := by
  have hnotall : ∃ k < c.v.length, getBool c.v k = false := by
    apply Classical.byContradiction
    intro hall
    have hall' : ∀ k < c.v.length, getBool c.v k = true := by
      intro k hk
      cases h : getBool c.v k with
      | true => rfl
      | false => exact absurd ⟨k, hk, h⟩ hall
    have hcount : countTrue c.v = c.v.length := by
      have aux : ∀ (l : List Bool), (∀ k < l.length, getBool l k = true) → countTrue l = l.length := by
        intro l hl
        induction l with
        | nil => rfl
        | cons b t ih =>
          have hb : b = true := by simpa [getBool] using hl 0 (Nat.zero_lt_succ _)
          subst hb
          simp only [countTrue, List.length_cons]
          rw [ih (fun k hk => by simpa [getBool] using hl (k + 1) (Nat.succ_lt_succ hk))]
      exact aux c.v hall'
    have hpos := pow2_pos c.d
    have hlen := c.hlen
    have hmeas := c.hmeas
    omega
  obtain ⟨k, hk, hfalse⟩ := hnotall
  rw [c.hlen] at hk
  refine ⟨pointOfIdx k, ?_⟩
  simp only [evalClopen, prefixIdx_pointOfIdx c.d k hk, hfalse]
  decide

theorem evalClopen_injective {c₁ c₂ : ClopenCode}
    (h : evalClopen c₁ = evalClopen c₂) : c₁ = c₂ := by
  have hiff : ∀ x, evalClopen c₁ x ↔ evalClopen c₂ x := fun x => by rw [h]
  have hd_eq : c₁.d = c₂.d := by
    apply Classical.byContradiction
    intro hne
    have hlt_case : ∀ a b : ClopenCode, a.d < b.d → (∀ x, evalClopen a x ↔ evalClopen b x) → False := by
      intro a b hab heq
      obtain ⟨k, hk, hdiff⟩ := b.hmin
      have hb_pos : b.d = (b.d - 1) + 1 := by have := b.hd; omega
      have hk1 : k < 2 ^ b.d := by
        have hlt : 2 ^ (b.d - 1) < 2 ^ b.d := Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have hk2 : k + 2 ^ (b.d - 1) < 2 ^ b.d := by
        have hpow2 : 2 ^ b.d = 2 ^ (b.d - 1) * 2 := by
          conv => lhs; rw [hb_pos]
          exact Nat.pow_succ 2 (b.d - 1)
        omega
      let x₁ := pointOfIdx k
      let x₂ := pointOfIdx (k + 2 ^ (b.d - 1))
      have hagree : ∀ i < a.d, x₁ i = x₂ i := by
        intro i hi
        have hi_lt : i < b.d - 1 := by omega
        simp only [x₁, x₂, pointOfIdx]
        have hsub : b.d - 1 = i + (b.d - 1 - i) := by omega
        have hdiv_pow : 2 ^ (b.d - 1) = 2 ^ i * 2 ^ (b.d - 1 - i) := by
          conv => lhs; rw [hsub]
          exact Nat.pow_add 2 i (b.d - 1 - i)
        have hpos_i : 0 < 2 ^ i := pow2_pos i
        have h2dvd : 2 ∣ 2 ^ (b.d - 1 - i) := by
          have hs : b.d - 1 - i = (b.d - 1 - i - 1) + 1 := by omega
          rw [hs, Nat.pow_succ]
          exact Nat.dvd_mul_left 2 _
        obtain ⟨q, hq⟩ := h2dvd
        have hcalc : (k + 2 ^ (b.d - 1)) / 2 ^ i = k / 2 ^ i + 2 * q := by
          rw [hdiv_pow, hq, Nat.mul_comm (2 ^ i) (2 * q), Nat.add_mul_div_right k (2 * q) hpos_i]
        rw [hcalc, Nat.add_mul_mod_self_left]
      have ha_eq : evalClopen a x₁ ↔ evalClopen a x₂ := evalClopen_depends a hagree
      have hb_eq : evalClopen b x₁ ↔ evalClopen b x₂ := (heq x₁).symm.trans (ha_eq.trans (heq x₂))
      simp only [evalClopen, x₁, x₂, prefixIdx_pointOfIdx b.d k hk1,
        prefixIdx_pointOfIdx b.d (k + 2 ^ (b.d - 1)) hk2] at hb_eq
      cases h1 : getBool b.v k <;> cases h2 : getBool b.v (k + 2 ^ (b.d - 1))
      · exact hdiff (h1.trans h2.symm)
      · rw [h1, h2] at hb_eq; exact Bool.false_ne_true (hb_eq.mpr rfl)
      · rw [h1, h2] at hb_eq; exact Bool.false_ne_true (hb_eq.mp rfl)
      · exact hdiff (h1.trans h2.symm)
    cases Nat.lt_trichotomy c₁.d c₂.d with
    | inl hlt => exact hlt_case c₁ c₂ hlt hiff
    | inr hge =>
      cases hge with
      | inl heq => exact hne heq
      | inr hgt => exact hlt_case c₂ c₁ hgt (fun x => (hiff x).symm)
  apply ClopenCode.ext
  apply list_bool_ext (by rw [c₁.hlen, c₂.hlen, hd_eq])
  intro k hk
  rw [c₁.hlen] at hk
  have hk₂ : k < 2 ^ c₂.d := by rwa [← hd_eq]
  have hx := hiff (pointOfIdx k)
  simp only [evalClopen, prefixIdx_pointOfIdx c₁.d k hk, prefixIdx_pointOfIdx c₂.d k hk₂] at hx
  cases h1 : getBool c₁.v k <;> cases h2 : getBool c₂.v k
  · rfl
  · rw [h1, h2] at hx; exact absurd (hx.mpr rfl) Bool.false_ne_true
  · rw [h1, h2] at hx; exact absurd (hx.mp rfl) Bool.false_ne_true
  · rfl

/-- Helper to build a `List Bool` of length `len` from a predicate `f : Nat -> Bool`. -/
def mkBoolList (f : Nat → Bool) : Nat → List Bool
  | 0 => []
  | n + 1 => mkBoolList f n ++ [f n]

theorem mkBoolList_length (f : Nat → Bool) (n : Nat) : (mkBoolList f n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [mkBoolList, ih]

theorem getBool_append_left (l₁ l₂ : List Bool) (k : Nat) (hk : k < l₁.length) :
    getBool (l₁ ++ l₂) k = getBool l₁ k := by
  induction l₁ generalizing k with
  | nil => simp at hk
  | cons b t ih =>
    cases k with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hk
      simpa [getBool] using ih k (Nat.lt_of_succ_lt_succ hk)

theorem getBool_append_right (l₁ l₂ : List Bool) (k : Nat) (hk : l₁.length ≤ k) :
    getBool (l₁ ++ l₂) k = getBool l₂ (k - l₁.length) := by
  induction l₁ generalizing k with
  | nil => simp [getBool]
  | cons b t ih =>
    cases k with
    | zero => simp at hk
    | succ k =>
      simp only [List.length_cons] at hk ⊢
      have hsub : k + 1 - (t.length + 1) = k - t.length := by omega
      rw [hsub]
      simpa [getBool] using ih k (by omega)

theorem getBool_mkBoolList (f : Nat → Bool) (n k : Nat) (hk : k < n) :
    getBool (mkBoolList f n) k = f k := by
  induction n with
  | zero => omega
  | succ n ih =>
    simp only [mkBoolList]
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hk) with
    | inl hlt =>
      rw [getBool_append_left _ _ k (by rw [mkBoolList_length]; exact hlt)]
      exact ih hlt
    | inr heq =>
      subst heq
      rw [getBool_append_right _ _ k (by rw [mkBoolList_length]; exact Nat.le_refl k)]
      rw [mkBoolList_length, Nat.sub_self]
      rfl

theorem countTrue_append (l₁ l₂ : List Bool) :
    countTrue (l₁ ++ l₂) = countTrue l₁ + countTrue l₂ := by
  induction l₁ with
  | nil => simp [countTrue]
  | cons b t ih => cases b <;> simp [countTrue, ih] <;> omega

theorem remove_mem_nat (n : Nat) (L : List Nat) (hL : n ∈ L) :
    ∃ L' : List Nat, L'.length + 1 = L.length ∧ ∀ x ∈ L, x ≠ n → x ∈ L' := by
  induction L with
  | nil => cases hL
  | cons a t iht =>
    cases hL with
    | head =>
      exact ⟨t, by simp, fun x hx hne => by
        cases hx with
        | head => exact absurd rfl hne
        | tail _ ht => exact ht⟩
    | tail _ ht =>
      obtain ⟨t', hlen', hmem'⟩ := iht ht
      refine ⟨a :: t', by simp [← hlen'], fun x hx hne => ?_⟩
      cases hx with
      | head => exact List.Mem.head _
      | tail _ hxt => exact List.Mem.tail _ (hmem' x hxt hne)

theorem countTrue_mkBoolList_le (f : Nat → Bool) (n : Nat)
    (S : List Nat) (hcover : ∀ k < n, f k = true → k ∈ S) :
    countTrue (mkBoolList f n) ≤ S.length := by
  induction n generalizing S with
  | zero => simp [mkBoolList, countTrue]
  | succ n ih =>
    simp only [mkBoolList, countTrue_append]
    cases hf : f n with
    | false =>
      simp only [countTrue, Nat.add_zero]
      exact ih S (fun k hk hfk => hcover k (Nat.lt_succ_of_lt hk) hfk)
    | true =>
      have hn_mem : n ∈ S := hcover n (Nat.lt_succ_self n) hf
      obtain ⟨S', hS'len, hS'mem⟩ := remove_mem_nat n S hn_mem
      have hprev : countTrue (mkBoolList f n) ≤ S'.length := by
        apply ih S'
        intro k hk hfk
        exact hS'mem k (hcover k (Nat.lt_succ_of_lt hk) hfk) (by omega)
      simp only [countTrue]
      omega

/-- Existence of an element in `{0, ..., M-1}` not in a list `L` when `L.length < M`. -/
theorem exists_not_mem_of_length_lt (L : List Nat) (M : Nat) (h : L.length < M) :
    ∃ k < M, k ∉ L := by
  induction M generalizing L with
  | zero => omega
  | succ M ih =>
    by_cases hM : M ∈ L
    · obtain ⟨L', hL'len, hL'mem⟩ := remove_mem_nat M L hM
      obtain ⟨k, hk, hk_not⟩ := ih L' (by omega)
      refine ⟨k, Nat.lt_succ_of_lt hk, fun hmem => hk_not (hL'mem k hmem (by omega))⟩
    · exact ⟨M, Nat.lt_succ_self M, hM⟩

/-- For any finite list of points `S` and any lower bound `d0`, there exists a `ClopenCode`
    of depth `d >= d0` covering every point in `S`. -/
theorem exists_clopenCode_covering (S : List Cantor) (d0 : Nat) :
    ∃ c : ClopenCode, c.d ≥ d0 ∧ ∀ x ∈ S, evalClopen c x := by
  let d := max (max d0 1) (2 * S.length + 3)
  have hd1 : d ≥ 1 := by omega
  have hd0 : d ≥ d0 := by omega
  have hpow_ge : ∀ n : Nat, n < 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [Nat.pow_succ]; omega
  have hhalf_gt : 2 * S.length + 1 < 2 ^ (d - 1) := by
    have h1 := hpow_ge (d - 1)
    omega
  let idxs := S.map (fun x => prefixIdx d x)
  let badHalf := idxs.map (fun k => k % 2 ^ (d - 1))
  have hbad_len : badHalf.length = S.length := by simp [badHalf, idxs]
  obtain ⟨k0, hk0_lt, hk0_not⟩ := exists_not_mem_of_length_lt badHalf (2 ^ (d - 1)) (by omega)
  have hk0_hi_not_idxs : k0 + 2 ^ (d - 1) ∉ idxs := by
    intro hmem
    have : (k0 + 2 ^ (d - 1)) % 2 ^ (d - 1) ∈ badHalf := List.mem_map_of_mem hmem
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hk0_lt] at this
    exact hk0_not this
  let f : Nat → Bool := fun k => decide (k = k0 ∨ k ∈ idxs)
  let v := mkBoolList f (2 ^ d)
  have hlen : v.length = 2 ^ d := mkBoolList_length f (2 ^ d)
  have hcount : countTrue v ≤ S.length + 1 := by
    have h1 := countTrue_mkBoolList_le f (2 ^ d) (k0 :: idxs) (fun k _ hfk => by
      simp only [f, decide_eq_true_eq] at hfk
      cases hfk with
      | inl heq => subst heq; exact List.Mem.head _
      | inr hmem => exact List.Mem.tail _ hmem)
    simp only [List.length_cons, idxs, List.length_map] at h1
    exact h1
  have hd_eq : d = (d - 1) + 1 := by omega
  have hmeas : 2 * countTrue v ≤ 2 ^ d := by
    have hpow2 : 2 ^ d = 2 ^ (d - 1) * 2 := by
      conv => lhs; rw [hd_eq]
      exact Nat.pow_succ 2 (d - 1)
    omega
  have hmin : ∃ k < 2 ^ (d - 1), getBool v k ≠ getBool v (k + 2 ^ (d - 1)) := by
    refine ⟨k0, hk0_lt, ?_⟩
    have hpow2 : 2 ^ d = 2 ^ (d - 1) * 2 := by
      conv => lhs; rw [hd_eq]
      exact Nat.pow_succ 2 (d - 1)
    have hk0_d : k0 < 2 ^ d := by omega
    have hk0_hi_d : k0 + 2 ^ (d - 1) < 2 ^ d := by omega
    rw [getBool_mkBoolList f (2 ^ d) k0 hk0_d, getBool_mkBoolList f (2 ^ d) (k0 + 2 ^ (d - 1)) hk0_hi_d]
    have h1 : f k0 = true := by simp [f]
    have h2 : f (k0 + 2 ^ (d - 1)) = false := by
      simp only [f, decide_eq_false_iff_not]
      intro hor
      cases hor with
      | inl heq => have := pow2_pos (d - 1); omega
      | inr hmem => exact hk0_hi_not_idxs hmem
    rw [h1, h2]
    decide
  refine ⟨⟨d, v, hd1, hlen, hmeas, hmin⟩, hd0, ?_⟩
  intro x hx
  simp only [evalClopen]
  rw [getBool_mkBoolList f (2 ^ d) (prefixIdx d x) (prefixIdx_lt d x)]
  simp only [f, decide_eq_true_eq]
  exact Or.inr (List.mem_map_of_mem hx)

/-- Distinct points in `Cantor` are separated by some `ClopenCode`. -/
theorem exists_clopenCode_separating {x y : Cantor} (hne : x ≠ y) :
    ∃ c : ClopenCode, evalClopen c x ∧ ¬ evalClopen c y := by
  have hex : ∃ i : Nat, x i ≠ y i := by
    apply Classical.byContradiction
    intro hall
    apply hne
    funext i
    apply Classical.byContradiction
    intro hi
    exact hall ⟨i, hi⟩
  obtain ⟨i, hi⟩ := hex
  let d := i + 1
  have hd1 : d ≥ 1 := by omega
  let kx := prefixIdx d x
  let ky := prefixIdx d y
  have hkx_lt : kx < 2 ^ d := prefixIdx_lt d x
  have hky_lt : ky < 2 ^ d := prefixIdx_lt d y
  have hkx_ne_ky : kx ≠ ky := by
    intro heq
    have hbit_eq : ∀ (n : Nat) (z : Cantor) (j : Nat), j < n →
        (prefixIdx n z / 2 ^ j) % 2 = if z j then 1 else 0 := by
      intro n z j hj
      induction n with
      | zero => omega
      | succ n ihn =>
        simp only [prefixIdx]
        cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
        | inl hlt =>
          have hsub : n = j + (n - j) := by omega
          have hpow : 2 ^ n = 2 ^ j * 2 ^ (n - j) := by
            conv => lhs; rw [hsub]
            exact Nat.pow_add 2 j (n - j)
          have hpos_j : 0 < 2 ^ j := pow2_pos j
          have h2dvd : 2 ∣ 2 ^ (n - j) := by
            have hs : n - j = (n - j - 1) + 1 := by omega
            rw [hs, Nat.pow_succ]
            exact Nat.dvd_mul_left 2 _
          obtain ⟨q, hq⟩ := h2dvd
          cases hzn : z n with
          | false => simp [ihn hlt]
          | true =>
            simp only [↓reduceIte]
            rw [hpow, hq, Nat.mul_comm (2 ^ j) (2 * q), Nat.add_mul_div_right _ (2 * q) hpos_j,
              Nat.add_mul_mod_self_left]
            exact ihn hlt
        | inr hjeq =>
          subst hjeq
          have hlt := prefixIdx_lt j z
          cases hzj : z j with
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
            rw [Nat.div_eq_of_lt hlt]
          | true =>
            simp only [↓reduceIte]
            have hpos_j : 0 < 2 ^ j := pow2_pos j
            have h1 : (prefixIdx j z + 2 ^ j) / 2 ^ j = prefixIdx j z / 2 ^ j + 1 := by
              have := Nat.add_mul_div_right (prefixIdx j z) 1 hpos_j
              simpa using this
            rw [h1, Nat.div_eq_of_lt hlt]
    have h1 := hbit_eq d x i (Nat.lt_succ_self i)
    have h2 := hbit_eq d y i (Nat.lt_succ_self i)
    change kx / 2 ^ i % 2 = _ at h1
    change ky / 2 ^ i % 2 = _ at h2
    rw [heq] at h1
    rw [h1] at h2
    cases hxi : x i <;> cases hyi : y i <;> simp [hxi, hyi] at h2 hi
  let f : Nat → Bool := fun k => decide (k = kx)
  let v := mkBoolList f (2 ^ d)
  have hlen : v.length = 2 ^ d := mkBoolList_length f (2 ^ d)
  have hcount : countTrue v ≤ 1 := by
    have := countTrue_mkBoolList_le f (2 ^ d) [kx] (fun k _ hfk => by
      simp only [f, decide_eq_true_eq] at hfk; subst hfk; exact List.Mem.head _)
    simpa using this
  have hmeas : 2 * countTrue v ≤ 2 ^ d := by
    have : 2 ≤ 2 ^ d := by
      have : d = i + 1 := rfl
      rw [this, Nat.pow_succ]
      have := pow2_pos i
      omega
    omega
  have hmin : ∃ k < 2 ^ (d - 1), getBool v k ≠ getBool v (k + 2 ^ (d - 1)) := by
    have hd_sub : d - 1 = i := by omega
    rw [hd_sub]
    by_cases hlo : kx < 2 ^ i
    · refine ⟨kx, hlo, ?_⟩
      have hhi : kx + 2 ^ i < 2 ^ d := by
        have : d = i + 1 := rfl; rw [this, Nat.pow_succ]; omega
      rw [getBool_mkBoolList f (2 ^ d) kx hkx_lt, getBool_mkBoolList f (2 ^ d) (kx + 2 ^ i) hhi]
      have hpos := pow2_pos i
      simp [f]
    · refine ⟨kx - 2 ^ i, ?_, ?_⟩
      · have : d = i + 1 := rfl; rw [this, Nat.pow_succ] at hkx_lt; omega
      · have hlo' : kx - 2 ^ i < 2 ^ d := by
          have : d = i + 1 := rfl; rw [this, Nat.pow_succ] at hkx_lt ⊢; omega
        have hhi' : kx - 2 ^ i + 2 ^ i = kx := by omega
        rw [hhi', getBool_mkBoolList f (2 ^ d) (kx - 2 ^ i) hlo', getBool_mkBoolList f (2 ^ d) kx hkx_lt]
        have hpos := pow2_pos i
        simp [f, show kx - 2 ^ i ≠ kx by omega]
  refine ⟨⟨d, v, hd1, hlen, hmeas, hmin⟩, ?_, ?_⟩
  · simp only [evalClopen]
    rw [getBool_mkBoolList f (2 ^ d) kx hkx_lt]
    simp [f]
  · simp only [evalClopen]
    rw [getBool_mkBoolList f (2 ^ d) ky hky_lt]
    simp [f, Ne.symm hkx_ne_ky]

/-! ### Section 3: Bijective enumeration of `ClopenCode` by `Nat` -/

/-- A natural number `m` is a valid code image iff it equals `encodeBools c.v` for some `c`. -/
def IsValidNat (m : Nat) : Prop :=
  ∃ c : ClopenCode, encodeBools c.v = m

theorem exists_validNat_ge (N : Nat) : ∃ m, m ≥ N ∧ IsValidNat m := by
  obtain ⟨c, hd, _⟩ := exists_clopenCode_covering [] N
  refine ⟨encodeBools c.v, ?_, ⟨c, rfl⟩⟩
  have h1 := encodeBools_ge_pow c.v
  rw [c.hlen] at h1
  have hpow_ge : ∀ n : Nat, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => have := pow2_pos n; rw [Nat.pow_succ]; omega
  have h2 := hpow_ge c.d
  have h3 := hpow_ge (2 ^ c.d)
  omega

/-- Least natural number `>= start` satisfying `IsValidNat`. -/
noncomputable def leastValidGe (start : Nat) : Nat :=
  natFind (exists_validNat_ge start)

theorem leastValidGe_spec (start : Nat) :
    leastValidGe start ≥ start ∧ IsValidNat (leastValidGe start) :=
  natFind_spec (exists_validNat_ge start)

theorem leastValidGe_min (start m : Nat) (hm : m ≥ start) (hv : IsValidNat m) :
    leastValidGe start ≤ m :=
  natFind_min (exists_validNat_ge start) ⟨hm, hv⟩

/-- Strictly increasing enumeration of all valid natural codes. -/
noncomputable def enumValid : Nat → Nat
  | 0 => leastValidGe 0
  | n + 1 => leastValidGe (enumValid n + 1)

theorem enumValid_isValid (n : Nat) : IsValidNat (enumValid n) := by
  cases n with
  | zero => exact (leastValidGe_spec 0).2
  | succ n => exact (leastValidGe_spec (enumValid n + 1)).2

theorem enumValid_strictMono_step (n : Nat) : enumValid n < enumValid (n + 1) := by
  have h := (leastValidGe_spec (enumValid n + 1)).1
  simp only [enumValid]
  omega

theorem enumValid_strictMono {a b : Nat} (h : a < b) : enumValid a < enumValid b := by
  induction b with
  | zero => omega
  | succ b ih =>
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with
    | inl hlt => exact Nat.lt_trans (ih hlt) (enumValid_strictMono_step b)
    | inr heq => subst heq; exact enumValid_strictMono_step a

theorem enumValid_injective {a b : Nat} (h : enumValid a = enumValid b) : a = b := by
  cases Nat.lt_trichotomy a b with
  | inl hlt => have := enumValid_strictMono hlt; omega
  | inr hge =>
    cases hge with
    | inl heq => exact heq
    | inr hgt => have := enumValid_strictMono hgt; omega

theorem enumValid_ge (n : Nat) : n ≤ enumValid n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih => have := enumValid_strictMono_step n; omega

theorem enumValid_surjective (m : Nat) (hm : IsValidNat m) : ∃ n : Nat, enumValid n = m := by
  have aux : ∀ k : Nat, ∀ m ≤ k, IsValidNat m → ∃ n : Nat, enumValid n = m := by
    intro k
    induction k with
    | zero =>
      intro m hm hvm
      have hm0 : m = 0 := by omega
      subst hm0
      refine ⟨0, ?_⟩
      have hle := leastValidGe_min 0 0 (Nat.le_refl 0) hvm
      simp only [enumValid]
      omega
    | succ k ih =>
      intro m hm hvm
      by_cases hle : m ≤ k
      · exact ih m hle hvm
      · have hmeq : m = k + 1 := by omega
        subst hmeq
        by_cases h0 : enumValid 0 ≥ k + 1
        · have hmin := leastValidGe_min 0 (k + 1) (Nat.zero_le _) hvm
          refine ⟨0, ?_⟩
          simp only [enumValid] at h0 ⊢
          omega
        · have hex : ∃ n, enumValid n < k + 1 ∧ enumValid (n + 1) ≥ k + 1 := by
            have find_step : ∀ r, enumValid 0 < k + 1 → enumValid r ≥ k + 1 →
                ∃ n < r, enumValid n < k + 1 ∧ enumValid (n + 1) ≥ k + 1 := by
              intro r hlt0 hger
              induction r with
              | zero => omega
              | succ r ihr =>
                by_cases hr : enumValid r ≥ k + 1
                · obtain ⟨n, hnr, h1, h2⟩ := ihr hr
                  exact ⟨n, Nat.lt_succ_of_lt hnr, h1, h2⟩
                · exact ⟨r, Nat.lt_succ_self r, by omega, hger⟩
            obtain ⟨n, _, h1, h2⟩ := find_step (k + 1) (by omega) (enumValid_ge (k + 1))
            exact ⟨n, h1, h2⟩
          obtain ⟨n, hlt, hge⟩ := hex
          have hmin := leastValidGe_min (enumValid n + 1) (k + 1) (by omega) hvm
          refine ⟨n + 1, ?_⟩
          simp only [enumValid] at hge ⊢
          omega
  exact aux m m (Nat.le_refl m) hm

/-- The `n`-th canonical `ClopenCode`. -/
noncomputable def nthCode (n : Nat) : ClopenCode :=
  Classical.choose (enumValid_isValid n)

theorem nthCode_encode (n : Nat) : encodeBools (nthCode n).v = enumValid n :=
  Classical.choose_spec (enumValid_isValid n)

theorem nthCode_injective {a b : Nat} (h : nthCode a = nthCode b) : a = b := by
  apply enumValid_injective
  rw [← nthCode_encode a, ← nthCode_encode b, h]

theorem nthCode_surjective (c : ClopenCode) : ∃ n : Nat, nthCode n = c := by
  obtain ⟨n, hn⟩ := enumValid_surjective (encodeBools c.v) ⟨c, rfl⟩
  refine ⟨n, ?_⟩
  apply ClopenCode.ext
  apply encodeBools_injective
  rw [nthCode_encode n, hn]

/-- Our counterexample cover `U_n` of `Cantor`: all canonical clopen sets of measure <= 1/2. -/
noncomputable def U (n : Nat) : Cantor → Prop :=
  evalClopen (nthCode n)

theorem U_isNontrivialOpenCover : IsNontrivialOpenCover U := by
  refine ⟨fun n => evalClopen_isOpen (nthCode n),
          fun n => evalClopen_nontrivial (nthCode n),
          fun m n h => nthCode_injective (evalClopen_injective h),
          fun x => ?_⟩
  obtain ⟨c, _, hx⟩ := exists_clopenCode_covering [x] 1
  obtain ⟨n, hn⟩ := nthCode_surjective c
  exact ⟨n, by simpa [U, hn] using hx x (List.Mem.head _)⟩

/-- `U` is a large omega-cover of `Cantor`: every finite list of points is covered by arbitrarily large `n`. -/
theorem U_isLargeOmegaCover (S : List Cantor) (N : Nat) :
    ∃ n ≥ N, ∀ x ∈ S, U n x := by
  let d0 := enumValid N + 1
  obtain ⟨c, hd, hcov⟩ := exists_clopenCode_covering S d0
  obtain ⟨n, hn⟩ := nthCode_surjective c
  have hpow_ge : ∀ k : Nat, k ≤ 2 ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => have := pow2_pos k; rw [Nat.pow_succ]; omega
  have hge_enum : enumValid n > enumValid N := by
    rw [← nthCode_encode n, hn]
    have h1 := encodeBools_ge_pow c.v
    rw [c.hlen] at h1
    have h2 := hpow_ge c.d
    have h3 := hpow_ge (2 ^ c.d)
    omega
  have hn_ge : n ≥ N := by
    apply Classical.byContradiction
    intro hlt
    have := enumValid_strictMono (show n < N by omega)
    omega
  refine ⟨n, hn_ge, ?_⟩
  intro x hx
  simpa [U, hn] using hcov x hx

theorem U_isLargeCover : IsLargeCover U := by
  refine ⟨U_isNontrivialOpenCover, fun x N => ?_⟩
  obtain ⟨n, hn, hcov⟩ := U_isLargeOmegaCover [x] N
  exact ⟨n, hn, hcov x (List.Mem.head _)⟩

/-! ### Section 4: `U` has NO gamma-subcover (pure `Nat` dyadic-density argument) -/

/-- Cylinder `[s]` in `Cantor` for a finite binary prefix `s : List Bool`. -/
def cyl (s : List Bool) (x : Cantor) : Prop :=
  ∀ i (hi : i < s.length), x i = s[i]

theorem cyl_nil (x : Cantor) : cyl [] x := by
  intro i hi; cases hi

theorem cyl_append_single {s : List Bool} {b : Bool} {x : Cantor} :
    cyl (s ++ [b]) x ↔ cyl s x ∧ x s.length = b := by
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · have hi' : i < (s ++ [b]).length := by simp; omega
      have := h i hi'
      simpa [List.getElem_append_left hi] using this
    · have hl : s.length < (s ++ [b]).length := by simp
      have := h s.length hl
      simpa [List.getElem_append_right (Nat.le_refl s.length)] using this
  · rintro ⟨hs, hb⟩ i hi
    simp only [List.length_append, List.length_singleton] at hi
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with
    | inl hlt =>
      rw [List.getElem_append_left hlt]
      exact hs i hlt
    | inr heq =>
      subst heq
      rw [List.getElem_append_right (Nat.le_refl s.length)]
      simpa using hb

/-- Number of length-`(s.length + k)` cylinders extending `s` that intersect `P`. -/
noncomputable def countHits (P : Cantor → Prop) (s : List Bool) : Nat → Nat
  | 0 => if ∃ x, cyl s x ∧ P x then 1 else 0
  | k + 1 => countHits P (s ++ [false]) k + countHits P (s ++ [true]) k

theorem countHits_le_pow (P : Cantor → Prop) (s : List Bool) (k : Nat) :
    countHits P s k ≤ 2 ^ k := by
  induction k generalizing s with
  | zero =>
    simp only [countHits, Nat.pow_zero]
    split <;> omega
  | succ k ih =>
    simp only [countHits, Nat.pow_succ]
    have h1 := ih (s ++ [false])
    have h2 := ih (s ++ [true])
    omega

theorem countHits_mono_pred {P Q : Cantor → Prop} (hPQ : ∀ x, P x → Q x)
    (s : List Bool) (k : Nat) : countHits P s k ≤ countHits Q s k := by
  induction k generalizing s with
  | zero =>
    simp only [countHits]
    split
    · rename_i h
      obtain ⟨x, hcx, hpx⟩ := h
      have hQ : ∃ y, cyl s y ∧ Q y := ⟨x, hcx, hPQ x hpx⟩
      simp only [hQ, ↓reduceIte]
      exact Nat.le_refl 1
    · exact Nat.zero_le _
  | succ k ih =>
    simp only [countHits]
    have h1 := ih (s ++ [false])
    have h2 := ih (s ++ [true])
    omega

theorem countHits_step_le (P : Cantor → Prop) (s : List Bool) (k : Nat) :
    countHits P s (k + 1) ≤ 2 * countHits P s k := by
  induction k generalizing s with
  | zero =>
    simp only [countHits]
    by_cases h : ∃ x, cyl s x ∧ P x
    · simp only [h, ↓reduceIte]
      have h0 : (if ∃ x, cyl (s ++ [false]) x ∧ P x then 1 else 0) ≤ 1 := by split <;> omega
      have h1 : (if ∃ x, cyl (s ++ [true]) x ∧ P x then 1 else 0) ≤ 1 := by split <;> omega
      omega
    · have h0 : ¬ ∃ x, cyl (s ++ [false]) x ∧ P x := by
        rintro ⟨x, hcx, hpx⟩
        exact h ⟨x, (cyl_append_single.mp hcx).1, hpx⟩
      have h1 : ¬ ∃ x, cyl (s ++ [true]) x ∧ P x := by
        rintro ⟨x, hcx, hpx⟩
        exact h ⟨x, (cyl_append_single.mp hcx).1, hpx⟩
      simp only [h, h0, h1, ↓reduceIte]
      omega
  | succ k ih =>
    have h1 := ih (s ++ [false])
    have h2 := ih (s ++ [true])
    show countHits P (s ++ [false]) (k + 1) + countHits P (s ++ [true]) (k + 1) ≤
         2 * (countHits P (s ++ [false]) k + countHits P (s ++ [true]) k)
    omega

/-- Density monotonicity: for `k₁ ≤ k₂`, `countHits P s k₂ ≤ countHits P s k₁ * 2^(k₂ - k₁)`. -/
theorem countHits_density_mono (P : Cantor → Prop) (s : List Bool) {k₁ k₂ : Nat} (hle : k₁ ≤ k₂) :
    countHits P s k₂ ≤ countHits P s k₁ * 2 ^ (k₂ - k₁) := by
  induction k₂ with
  | zero =>
    have h1 : k₁ = 0 := by omega
    subst h1
    simp
  | succ k₂ ih =>
    cases Nat.lt_or_eq_of_le hle with
    | inl hlt =>
      have hle' : k₁ ≤ k₂ := Nat.le_of_lt_succ hlt
      have hstep := countHits_step_le P s k₂
      have hind := ih hle'
      have hsub : k₂ + 1 - k₁ = (k₂ - k₁) + 1 := by omega
      rw [hsub, Nat.pow_succ]
      have hmul : 2 * countHits P s k₂ ≤ 2 * (countHits P s k₁ * 2 ^ (k₂ - k₁)) :=
        Nat.mul_le_mul_left 2 hind
      have hcomm : 2 * (countHits P s k₁ * 2 ^ (k₂ - k₁)) = countHits P s k₁ * (2 ^ (k₂ - k₁) * 2) := by
        rw [← Nat.mul_assoc, Nat.mul_comm 2 (countHits P s k₁), Nat.mul_assoc, Nat.mul_comm 2 (2 ^ (k₂ - k₁))]
      omega
    | inr heq =>
      subst heq
      simp

/-- List of all binary strings of length `a`. -/
def allStrings : Nat → List (List Bool)
  | 0 => [[]]
  | a + 1 => (allStrings a).map (fun t => false :: t) ++ (allStrings a).map (fun t => true :: t)

theorem allStrings_length (a : Nat) : (allStrings a).length = 2 ^ a := by
  induction a with
  | zero => rfl
  | succ a ih =>
    simp only [allStrings, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

/-- Sum of a `Nat`-valued function over a list. -/
def listSum {α : Type} (f : α → Nat) : List α → Nat
  | [] => 0
  | x :: xs => f x + listSum f xs

theorem listSum_append {α : Type} (f : α → Nat) (l₁ l₂ : List α) :
    listSum f (l₁ ++ l₂) = listSum f l₁ + listSum f l₂ := by
  induction l₁ with
  | nil => simp [listSum]
  | cons x xs ih => simp [listSum, ih, Nat.add_assoc]

theorem listSum_map {α β : Type} (f : β → Nat) (g : α → β) (l : List α) :
    listSum f (l.map g) = listSum (fun x => f (g x)) l := by
  induction l with
  | nil => rfl
  | cons x xs ih => simp [listSum, ih]

theorem listSum_le_listSum {α : Type} {f g : α → Nat} (l : List α) (h : ∀ x ∈ l, f x ≤ g x) :
    listSum f l ≤ listSum g l := by
  induction l with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
    simp only [listSum]
    have h1 := h x (List.Mem.head _)
    have h2 := ih (fun y hy => h y (List.Mem.tail _ hy))
    omega

/-- Partition identity: `countHits P s (a + b) = sum_{t ∈ allStrings a} countHits P (s ++ t) b`. -/
theorem countHits_add (P : Cantor → Prop) (s : List Bool) (a b : Nat) :
    countHits P s (a + b) = listSum (fun t => countHits P (s ++ t) b) (allStrings a) := by
  induction a generalizing s with
  | zero =>
    simp [allStrings, listSum]
  | succ a ih =>
    have hadd : (a + 1) + b = (a + b) + 1 := by omega
    rw [hadd]
    simp only [countHits, allStrings, listSum_append, listSum_map]
    have h0 := ih (s ++ [false])
    have h1 := ih (s ++ [true])
    have heq0 : (fun t => countHits P (s ++ false :: t) b) = (fun t => countHits P ((s ++ [false]) ++ t) b) := by
      funext t; simp [List.append_assoc]
    have heq1 : (fun t => countHits P (s ++ true :: t) b) = (fun t => countHits P ((s ++ [true]) ++ t) b) := by
      funext t; simp [List.append_assoc]
    rw [heq0, heq1, ← h0, ← h1]

/-- For a clopen code `c`, `countHits (evalClopen c) [] c.d = countTrue c.v`. -/
theorem countHits_evalClopen (c : ClopenCode) :
    countHits (evalClopen c) [] c.d = countTrue c.v := by
  have hgen : ∀ (d : Nat) (f : Nat → Bool),
      countHits (fun x => f (prefixIdx d x) = true) [] d = countTrue (mkBoolList f (2 ^ d)) := by
    intro d
    induction d with
    | zero =>
      intro f
      simp only [countHits, Nat.pow_zero, mkBoolList, List.nil_append]
      by_cases hf : f 0 = true
      · have hex : ∃ x, cyl [] x ∧ f (prefixIdx 0 x) = true := ⟨fun _ => false, cyl_nil _, hf⟩
        simp only [hex, ↓reduceIte, hf, countTrue]
      · have hf' : f 0 = false := by cases h : f 0 with | false => rfl | true => exact absurd h hf
        have hno : ¬ ∃ x, cyl [] x ∧ f (prefixIdx 0 x) = true := fun ⟨_, _, hx⟩ => hf hx
        simp only [hno, ↓reduceIte, hf', countTrue]
    | succ d ih =>
      intro f
      have hshift : ∀ (b : Bool),
          countHits (fun x => f (prefixIdx (d + 1) x) = true) [b] d =
          countHits (fun y => f ((if b then 1 else 0) + 2 * prefixIdx d y) = true) [] d := by
        intro b
        have hstep : ∀ (k : Nat) (s : List Bool),
            countHits (fun x => f (prefixIdx (d + 1) x) = true) (b :: s) k =
            countHits (fun y => f ((if b then 1 else 0) + 2 * prefixIdx d y) = true) s k := by
          intro k
          induction k with
          | zero =>
            intro s
            simp only [countHits]
            have hiff : (∃ x, cyl (b :: s) x ∧ f (prefixIdx (d + 1) x) = true) ↔
                (∃ y, cyl s y ∧ f ((if b then 1 else 0) + 2 * prefixIdx d y) = true) := by
              have hpre_shift : ∀ (m : Nat) (x : Cantor),
                  prefixIdx (m + 1) x = (if x 0 then 1 else 0) + 2 * prefixIdx m (fun i => x (i + 1)) := by
                intro m x
                induction m with
                | zero => simp [prefixIdx]
                | succ m ihm =>
                  change prefixIdx (m + 1) x + (if x (m + 1) then 2 ^ (m + 1) else 0) =
                         (if x 0 then 1 else 0) + 2 * (prefixIdx m (fun i => x (i + 1)) + (if x (m + 1) then 2 ^ m else 0))
                  rw [ihm, Nat.pow_succ]
                  cases x (m + 1) <;> simp <;> omega
              constructor
              · rintro ⟨x, hcx, hfx⟩
                refine ⟨fun i => x (i + 1), fun i hi => ?_, ?_⟩
                · have := hcx (i + 1) (Nat.succ_lt_succ hi)
                  simpa using this
                · have hx0 : x 0 = b := by simpa using hcx 0 (Nat.zero_lt_succ _)
                  rw [hpre_shift d x, hx0] at hfx
                  exact hfx
              · rintro ⟨y, hcy, hfy⟩
                let x : Cantor := fun i => match i with | 0 => b | j + 1 => y j
                refine ⟨x, ?_, ?_⟩
                · intro i hi
                  cases i with
                  | zero => rfl
                  | succ j => simpa [x] using hcy j (Nat.lt_of_succ_lt_succ hi)
                · rw [hpre_shift d x]
                  simpa [x] using hfy
            by_cases h : ∃ y, cyl s y ∧ f ((if b then 1 else 0) + 2 * prefixIdx d y) = true
            · have h' := hiff.mpr h
              simp only [h, h', ↓reduceIte]
            · have h' : ¬ ∃ x, cyl (b :: s) x ∧ f (prefixIdx (d + 1) x) = true := fun hx => h (hiff.mp hx)
              simp only [h, h', ↓reduceIte]
          | succ k ihk =>
            intro s
            simp only [countHits]
            have h0 := ihk (s ++ [false])
            have h1 := ihk (s ++ [true])
            simp only [List.cons_append] at h0 h1 ⊢
            rw [h0, h1]
        exact hstep d []
      have hsplit_count : ∀ (m : Nat),
          countTrue (mkBoolList f (2 * m)) =
          countTrue (mkBoolList (fun j => f (2 * j)) m) +
          countTrue (mkBoolList (fun j => f (1 + 2 * j)) m) := by
        intro m
        induction m with
        | zero => simp [mkBoolList, countTrue]
        | succ m ihm =>
          have h2m : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
          rw [h2m]
          simp only [mkBoolList, countTrue_append, ihm]
          have h1 : 2 * m + 1 = 1 + 2 * m := by omega
          rw [h1]
          cases f (2 * m) <;> cases f (1 + 2 * m) <;> simp [countTrue] <;> omega
      simp only [countHits, List.nil_append]
      rw [hshift false, hshift true]
      simp only [Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
      rw [ih (fun j => f (2 * j)), ih (fun j => f (1 + 2 * j))]
      have hpow : 2 ^ (d + 1) = 2 * 2 ^ d := by rw [Nat.pow_succ, Nat.mul_comm]
      rw [hpow, hsplit_count (2 ^ d)]
  have h1 := hgen c.d (fun k => getBool c.v k)
  have hv_eq : mkBoolList (fun k => getBool c.v k) (2 ^ c.d) = c.v := by
    apply list_bool_ext (by rw [mkBoolList_length, c.hlen])
    intro k hk
    rw [mkBoolList_length] at hk
    exact getBool_mkBoolList (fun j => getBool c.v j) (2 ^ c.d) k hk
  rw [hv_eq] at h1
  exact h1

/-- Pure-Nat convergence lemma: a decreasing sequence of densities `c(k)/2^k` in `[0,1]`
    eventually drops by less than `δ / (2*q)` forever. -/
theorem exists_density_plateau (P : Cantor → Prop) (s : List Bool) (start q δ : Nat)
    (_hq : q > 0) (hδ : δ > 0) :
    ∃ a ≥ start, ∀ b : Nat,
      (countHits P s a * 2 ^ b - countHits P s (a + b)) * (2 * q) < δ * 2 ^ (a + b) := by
  apply Classical.byContradiction
  intro hnone
  have hstep : ∀ a ≥ start, ∃ a' ≥ a,
      countHits P s a' * (2 * q) + δ * 2 ^ a' ≤ countHits P s a * 2 ^ (a' - a) * (2 * q) := by
    intro a ha
    have hnot : ¬ ∀ b, (countHits P s a * 2 ^ b - countHits P s (a + b)) * (2 * q) < δ * 2 ^ (a + b) :=
      fun hall => hnone ⟨a, ha, hall⟩
    have hex : ∃ b, δ * 2 ^ (a + b) ≤ (countHits P s a * 2 ^ b - countHits P s (a + b)) * (2 * q) := by
      apply Classical.byContradiction
      intro hno
      apply hnot
      intro b
      apply Classical.byContradiction
      intro hge
      exact hno ⟨b, by omega⟩
    obtain ⟨b, hb⟩ := hex
    refine ⟨a + b, by omega, ?_⟩
    have hmono := countHits_density_mono P s (show a ≤ a + b by omega)
    have hsub : a + b - a = b := by omega
    rw [hsub] at hmono ⊢
    rw [Nat.sub_mul] at hb
    have hmul_mono : countHits P s (a + b) * (2 * q) ≤ countHits P s a * 2 ^ b * (2 * q) :=
      Nat.mul_le_mul_right (2 * q) hmono
    omega
  have hchain : ∀ t : Nat, ∃ a ≥ start,
      countHits P s a * (2 * q) + t * δ * 2 ^ a ≤ 2 * q * 2 ^ a := by
    intro t
    induction t with
    | zero =>
      refine ⟨start, Nat.le_refl start, ?_⟩
      simp only [Nat.zero_mul, Nat.add_zero]
      have hle := countHits_le_pow P s start
      have := Nat.mul_le_mul_right (2 * q) hle
      rw [Nat.mul_comm (2 ^ start) (2 * q)] at this
      exact this
    | succ t iht =>
      obtain ⟨a, ha, hineq⟩ := iht
      obtain ⟨a', ha', hdrop⟩ := hstep a ha
      refine ⟨a', by omega, ?_⟩
      have hsub : a' = a + (a' - a) := by omega
      have hpow : 2 ^ a' = 2 ^ a * 2 ^ (a' - a) := by
        conv => lhs; rw [hsub]
        exact Nat.pow_add 2 a (a' - a)
      have hmul := Nat.mul_le_mul_right (2 ^ (a' - a)) hineq
      rw [Nat.add_mul, Nat.mul_assoc (t * δ), ← hpow, Nat.mul_assoc (2 * q), ← hpow] at hmul
      have hrearr : countHits P s a * (2 * q) * 2 ^ (a' - a) =
          countHits P s a * 2 ^ (a' - a) * (2 * q) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 * q) (2 ^ (a' - a)), ← Nat.mul_assoc]
      rw [hrearr] at hmul
      have hsucc : (t + 1) * δ * 2 ^ a' = t * δ * 2 ^ a' + δ * 2 ^ a' := by
        rw [Nat.succ_mul, Nat.add_mul]
      rw [hsucc]
      omega
  obtain ⟨a, _, hineq⟩ := hchain (2 * q + 1)
  have hpos : 0 < 2 ^ a := pow2_pos a
  have h1 : (2 * q + 1) * δ ≥ 2 * q + 1 := by
    have := Nat.mul_le_mul_left (2 * q + 1) hδ
    omega
  have h2 : (2 * q + 1) * δ * 2 ^ a ≥ (2 * q + 1) * 2 ^ a :=
    Nat.mul_le_mul_right (2 ^ a) h1
  have h3 : (2 * q + 1) * 2 ^ a = 2 * q * 2 ^ a + 2 ^ a := by rw [Nat.succ_mul]
  omega

/-- Inductive step of the dyadic-density argument: avoid `K d` while keeping density `< 1`. -/
theorem dyadic_avoid_step (K : Nat → Cantor → Prop)
    (hmono : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ x, K m₁ x → K m₂ x)
    (s : List Bool) (p q d : Nat) (hpq : p < q)
    (hbound : ∀ m : Nat, ∃ k : Nat, countHits (K m) s k * q ≤ p * 2 ^ k) :
    ∃ t : List Bool, (∃ ext : List Bool, t = s ++ ext) ∧
      (¬ ∃ x, cyl t x ∧ K d x) ∧
      (∃ p' q', p' < q' ∧ ∀ m : Nat, ∃ k : Nat, countHits (K m) t k * q' ≤ p' * 2 ^ k) := by
  have hq : q > 0 := by omega
  let δ := q - p
  have hδ : δ > 0 := by omega
  obtain ⟨kd, hkd⟩ := hbound d
  obtain ⟨a, ha_ge, hplat⟩ := exists_density_plateau (K d) s kd q δ hq hδ
  let p' := 2 * q - δ
  let q' := 2 * q
  have hp'q' : p' < q' := by omega
  apply Classical.byContradiction
  intro hnone
  have hfail : ∀ ext ∈ allStrings a,
      (¬ ∃ x, cyl (s ++ ext) x ∧ K d x) →
      ∃ m : Nat, ∀ b : Nat, p' * 2 ^ b < countHits (K m) (s ++ ext) b * q' := by
    intro ext _ havoid
    apply Classical.byContradiction
    intro hgood
    apply hnone
    refine ⟨s ++ ext, ⟨ext, rfl⟩, havoid, p', q', hp'q', ?_⟩
    intro m
    apply Classical.byContradiction
    intro hnot
    apply hgood
    refine ⟨m, fun b => ?_⟩
    apply Classical.byContradiction
    intro hle
    exact hnot ⟨b, by omega⟩
  have hmax : ∀ (L : List (List Bool)), (∀ ext ∈ L, ext ∈ allStrings a) →
      ∃ M ≥ d, ∀ ext ∈ L, (¬ ∃ x, cyl (s ++ ext) x ∧ K d x) →
        ∀ b : Nat, p' * 2 ^ b < countHits (K M) (s ++ ext) b * q' := by
    intro L hL
    induction L with
    | nil => exact ⟨d, Nat.le_refl d, fun _ h => by cases h⟩
    | cons ext rest ih =>
      obtain ⟨M₁, hM₁d, hrest⟩ := ih (fun u hu => hL u (List.Mem.tail _ hu))
      by_cases hav : ¬ ∃ x, cyl (s ++ ext) x ∧ K d x
      · obtain ⟨m, hm⟩ := hfail ext (hL ext (List.Mem.head _)) hav
        refine ⟨max M₁ m, by omega, fun u hu huv b => ?_⟩
        cases hu with
        | head =>
          have h1 := hm b
          have h2 := countHits_mono_pred (hmono m (max M₁ m) (Nat.le_max_right M₁ m)) (s ++ ext) b
          have h3 := Nat.mul_le_mul_right q' h2
          omega
        | tail _ hru =>
          have h1 := hrest u hru huv b
          have h2 := countHits_mono_pred (hmono M₁ (max M₁ m) (Nat.le_max_left M₁ m)) (s ++ u) b
          have h3 := Nat.mul_le_mul_right q' h2
          omega
      · refine ⟨M₁, hM₁d, fun u hu huv b => ?_⟩
        cases hu with
        | head => exact absurd huv hav
        | tail _ hru => exact hrest u hru huv b
  obtain ⟨M, hMd, hM⟩ := hmax (allStrings a) (fun _ h => h)
  obtain ⟨kM, hkM⟩ := hbound M
  let b := kM
  have hMb : countHits (K M) s (a + b) * q ≤ p * 2 ^ (a + b) := by
    have hle : kM ≤ a + b := by omega
    have hm := countHits_density_mono (K M) s hle
    have hmul := Nat.mul_le_mul_right q hm
    have hrearr : countHits (K M) s kM * 2 ^ (a + b - kM) * q =
        countHits (K M) s kM * q * 2 ^ (a + b - kM) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (a + b - kM)) q, ← Nat.mul_assoc]
    rw [hrearr] at hmul
    have h2 := Nat.mul_le_mul_right (2 ^ (a + b - kM)) hkM
    have hpow : 2 ^ kM * 2 ^ (a + b - kM) = 2 ^ (a + b) := by
      rw [← Nat.pow_add]; congr 1; omega
    have h2' : countHits (K M) s kM * q * 2 ^ (a + b - kM) ≤ p * 2 ^ (a + b) := by
      rw [← hpow, ← Nat.mul_assoc]
      exact h2
    omega
  have hpartM := countHits_add (K M) s a b
  have hpartD := countHits_add (K d) s a b
  have hpartD0 := countHits_add (K d) s a 0
  simp only [Nat.add_zero] at hpartD0
  have hterm : ∀ ext ∈ allStrings a,
      (if ∃ x, cyl (s ++ ext) x ∧ K d x
       then countHits (K d) (s ++ ext) b * q'
       else p' * 2 ^ b) ≤ countHits (K M) (s ++ ext) b * q' := by
    intro ext hext
    by_cases hhit : ∃ x, cyl (s ++ ext) x ∧ K d x
    · simp only [hhit, ↓reduceIte]
      exact Nat.mul_le_mul_right q' (countHits_mono_pred (hmono d M hMd) (s ++ ext) b)
    · simp only [hhit, ↓reduceIte]
      exact Nat.le_of_lt (hM ext hext hhit b)
  have hsum_le :
      listSum (fun ext =>
        if ∃ x, cyl (s ++ ext) x ∧ K d x
        then countHits (K d) (s ++ ext) b * q'
        else p' * 2 ^ b) (allStrings a) ≤
      listSum (fun ext => countHits (K M) (s ++ ext) b * q') (allStrings a) :=
    listSum_le_listSum (allStrings a) hterm
  have hsum_mul : ∀ {α : Type} (f : α → Nat) (c : Nat) (l : List α),
      listSum (fun x => f x * c) l = listSum f l * c := by
    intro α f c l
    induction l with
    | nil => simp [listSum]
    | cons x xs ih => simp [listSum, ih, Nat.add_mul]
  rw [hsum_mul, ← hpartM] at hsum_le
  have havoid_zero : ∀ ext, (¬ ∃ x, cyl (s ++ ext) x ∧ K d x) → countHits (K d) (s ++ ext) b = 0 := by
    intro ext hno
    have hm := countHits_density_mono (K d) (s ++ ext) (Nat.zero_le b)
    simp only [countHits, hno, ↓reduceIte, Nat.zero_mul] at hm
    omega
  have hsum_lhs : ∀ (l : List (List Bool)),
      listSum (fun ext =>
        if ∃ x, cyl (s ++ ext) x ∧ K d x
        then countHits (K d) (s ++ ext) b * q'
        else p' * 2 ^ b) l +
      listSum (fun ext => if ∃ x, cyl (s ++ ext) x ∧ K d x then p' * 2 ^ b else 0) l =
      listSum (fun ext => countHits (K d) (s ++ ext) b * q') l +
      l.length * (p' * 2 ^ b) := by
    intro l
    induction l with
    | nil => simp [listSum]
    | cons ext rest ih =>
      simp only [listSum, List.length_cons, Nat.succ_mul]
      by_cases hhit : ∃ x, cyl (s ++ ext) x ∧ K d x
      · simp only [hhit, ↓reduceIte]
        omega
      · simp only [hhit, ↓reduceIte, havoid_zero ext hhit, Nat.zero_mul]
        omega
  have hlhs := hsum_lhs (allStrings a)
  rw [allStrings_length a, hsum_mul, ← hpartD] at hlhs
  have hsum_hit : listSum (fun ext => if ∃ x, cyl (s ++ ext) x ∧ K d x then p' * 2 ^ b else 0) (allStrings a) =
      countHits (K d) s a * (p' * 2 ^ b) := by
    rw [hpartD0]
    have aux : ∀ (l : List (List Bool)),
        listSum (fun ext => if ∃ x, cyl (s ++ ext) x ∧ K d x then p' * 2 ^ b else 0) l =
        listSum (fun ext => countHits (K d) (s ++ ext) 0) l * (p' * 2 ^ b) := by
      intro l
      induction l with
      | nil => simp [listSum]
      | cons ext rest ih =>
        simp only [listSum, countHits, ih, Nat.add_mul]
        by_cases hhit : ∃ x, cyl (s ++ ext) x ∧ K d x
        · simp only [hhit, ↓reduceIte, Nat.one_mul]
        · simp only [hhit, ↓reduceIte, Nat.zero_mul]
    exact aux (allStrings a)
  rw [hsum_hit] at hlhs
  have hcomb : countHits (K d) s (a + b) * q' + 2 ^ a * (p' * 2 ^ b) ≤
      countHits (K M) s (a + b) * q' + countHits (K d) s a * (p' * 2 ^ b) := by omega
  have hMb' : countHits (K M) s (a + b) * q' ≤ 2 * p * 2 ^ (a + b) := by
    have h1 : countHits (K M) s (a + b) * q' = 2 * (countHits (K M) s (a + b) * q) := by
      simp only [q']
      rw [← Nat.mul_assoc, Nat.mul_comm (countHits (K M) s (a + b)) 2, Nat.mul_assoc]
    rw [h1]
    have h2 := Nat.mul_le_mul_left 2 hMb
    rw [Nat.mul_assoc 2 p (2 ^ (a + b))]
    exact h2
  have hplat_b := hplat b
  have hmono_ab := countHits_density_mono (K d) s (show a ≤ a + b by omega)
  have hsub_ab : a + b - a = b := by omega
  rw [hsub_ab] at hmono_ab
  rw [Nat.sub_mul] at hplat_b
  have hpow_ab : 2 ^ a * (p' * 2 ^ b) = p' * 2 ^ (a + b) := by
    rw [Nat.pow_add, Nat.mul_comm p' (2 ^ b), ← Nat.mul_assoc, Nat.mul_comm (2 ^ a * 2 ^ b) p']
  have hcd_le : countHits (K d) s a * (p' * 2 ^ b) ≤ countHits (K d) s a * 2 ^ b * (2 * q) := by
    have h1 : p' * 2 ^ b ≤ 2 ^ b * (2 * q) := by
      rw [Nat.mul_comm (2 ^ b) (2 * q)]
      exact Nat.mul_le_mul_right (2 ^ b) (by omega)
    have h2 := Nat.mul_le_mul_left (countHits (K d) s a) h1
    rw [Nat.mul_assoc (countHits (K d) s a) (2 ^ b) (2 * q)]
    exact h2
  have h2q_split : 2 * p * 2 ^ (a + b) + δ * 2 ^ (a + b) = p' * 2 ^ (a + b) := by
    rw [← Nat.add_mul]
    congr 1
    omega
  rw [hpow_ab] at hcomb
  simp only [q'] at hcomb hMb'
  omega

/-- The cover `U` has NO gamma-subcover of `Cantor`. -/
theorem U_not_hasGammaSubcover : ¬ HasGammaSubcover U := by
  rintro ⟨S, hSinf, hSgamma⟩
  let nextS : Nat → Nat := fun k => natFind (hSinf k)
  let seq : Nat → Nat := Nat.rec (nextS 0) (fun _ prev => nextS (prev + 1))
  have hseq_mem : ∀ k, S (seq k) := by
    intro k
    cases k with
    | zero => exact (natFind_spec (hSinf 0)).2
    | succ k => exact (natFind_spec (hSinf (seq k + 1))).2
  have hseq_ge : ∀ k, k ≤ seq k := by
    intro k
    induction k with
    | zero => exact Nat.zero_le _
    | succ k ih =>
      have h : nextS (seq k + 1) ≥ seq k + 1 := (natFind_spec (hSinf (seq k + 1))).1
      show k + 1 ≤ nextS (seq k + 1)
      omega
  let K : Nat → Cantor → Prop := fun m x => ∀ k ≥ m, U (seq k) x
  have hK_mono : ∀ m₁ m₂, m₁ ≤ m₂ → ∀ x, K m₁ x → K m₂ x :=
    fun _ _ hle _ hx k hk => hx k (Nat.le_trans hle hk)
  have hK_cover : ∀ x : Cantor, ∃ m, K m x := by
    intro x
    obtain ⟨N, hN⟩ := hSgamma x
    refine ⟨N, fun k hk => ?_⟩
    exact hN (seq k) (Nat.le_trans hk (hseq_ge k)) (hseq_mem k)
  have hinit : ∀ m : Nat, ∃ k : Nat, countHits (K m) [] k * 2 ≤ 1 * 2 ^ k := by
    intro m
    let c := nthCode (seq m)
    refine ⟨c.d, ?_⟩
    have hle : countHits (K m) [] c.d ≤ countHits (evalClopen c) [] c.d :=
      countHits_mono_pred (fun x hx => hx m (Nat.le_refl m)) [] c.d
    rw [countHits_evalClopen c] at hle
    have hmeas := c.hmeas
    omega
  let State := { st : List Bool × Nat × Nat //
    st.2.1 < st.2.2 ∧ ∀ m, ∃ k, countHits (K m) st.1 k * st.2.2 ≤ st.2.1 * 2 ^ k }
  let step : Nat → State → State := fun d st =>
    let hex := dyadic_avoid_step K hK_mono st.1.1 st.1.2.1 st.1.2.2 d st.2.1 st.2.2
    let t := Classical.choose hex
    let hspec := Classical.choose_spec hex
    let p' := Classical.choose hspec.2.2
    let hp' := Classical.choose_spec hspec.2.2
    let q' := Classical.choose hp'
    let hq' := Classical.choose_spec hp'
    ⟨(t, p', q'), hq'⟩
  let s0 : State := ⟨([], 1, 2), by show (1 : Nat) < 2; omega, hinit⟩
  let chain : Nat → State := Nat.rec s0 (fun d prev => step d prev)
  have hchain_ext : ∀ d, ∃ ext, (chain (d + 1)).1.1 = (chain d).1.1 ++ ext := by
    intro d
    exact (Classical.choose_spec (dyadic_avoid_step K hK_mono (chain d).1.1 (chain d).1.2.1 (chain d).1.2.2 d (chain d).2.1 (chain d).2.2)).1
  have hchain_avoid : ∀ d, ¬ ∃ x, cyl (chain (d + 1)).1.1 x ∧ K d x := by
    intro d
    exact (Classical.choose_spec (dyadic_avoid_step K hK_mono (chain d).1.1 (chain d).1.2.1 (chain d).1.2.2 d (chain d).2.1 (chain d).2.2)).2.1
  have hchain_prefix : ∀ d₁ d₂, d₁ ≤ d₂ → ∃ ext, (chain d₂).1.1 = (chain d₁).1.1 ++ ext := by
    intro d₁ d₂ hle
    induction d₂ with
    | zero =>
      have : d₁ = 0 := by omega
      subst this
      exact ⟨[], by simp⟩
    | succ d₂ ih =>
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
        obtain ⟨ext₁, hext₁⟩ := ih (Nat.le_of_lt_succ hlt)
        obtain ⟨ext₂, hext₂⟩ := hchain_ext d₂
        exact ⟨ext₁ ++ ext₂, by rw [hext₂, hext₁, List.append_assoc]⟩
      | inr heq =>
        subst heq
        exact ⟨[], by simp⟩
  let x_lim : Cantor := fun i =>
    if h : ∃ d, i < (chain d).1.1.length then
      let d := Classical.choose h
      (chain d).1.1[i]'(Classical.choose_spec h)
    else false
  have getElem_prefix_eq : ∀ (l₁ l₂ ext : List Bool) (i : Nat) (h1 : i < l₁.length) (h2 : i < l₂.length),
      l₂ = l₁ ++ ext → l₂[i]'h2 = l₁[i]'h1 := by
    intro l₁ l₂ ext i h1 h2 heq
    subst heq
    exact List.getElem_append_left h1
  have hx_lim_cyl' : ∀ d, cyl (chain d).1.1 x_lim := by
    intro d i hi
    have hex : ∃ d', i < (chain d').1.1.length := ⟨d, hi⟩
    show (if h : ∃ d', i < (chain d').1.1.length then
            (chain (Classical.choose h)).1.1[i]'(Classical.choose_spec h)
          else false) = (chain d).1.1[i]'hi
    rw [dite_eq_left_of_eq_true (eq_true hex)]
    let d' := Classical.choose hex
    have hi' : i < (chain d').1.1.length := Classical.choose_spec hex
    cases Nat.le_total d d' with
    | inl hle =>
      obtain ⟨ext, hext⟩ := hchain_prefix d d' hle
      exact getElem_prefix_eq (chain d).1.1 (chain d').1.1 ext i hi hi' hext
    | inr hle =>
      obtain ⟨ext, hext⟩ := hchain_prefix d' d hle
      exact (getElem_prefix_eq (chain d').1.1 (chain d).1.1 ext i hi' hi hext).symm
  obtain ⟨m, hm⟩ := hK_cover x_lim
  exact hchain_avoid m ⟨x_lim, hx_lim_cyl' (m + 1), hm⟩

/-! ### Section 5: Compactness of finite powers `(Fin k -> Cantor)` -/

/-- A point `z : Fin k -> Cantor` agrees with a prefix tuple `p : List (Fin k -> Bool)` on the first `p.length` coordinates. -/
def prodCyl {k : Nat} (p : List (Fin k → Bool)) (z : Fin k → Cantor) : Prop :=
  ∀ r (hr : r < p.length) (i : Fin k), z i r = p[r] i

theorem prodCyl_nil {k : Nat} (z : Fin k → Cantor) : prodCyl ([] : List (Fin k → Bool)) z := by
  intro r hr; cases hr

theorem prodCyl_append {k : Nat} {p : List (Fin k → Bool)} {v : Fin k → Bool} {z : Fin k → Cantor} :
    prodCyl (p ++ [v]) z ↔ prodCyl p z ∧ ∀ i : Fin k, z i p.length = v i := by
  constructor
  · intro h
    refine ⟨fun r hr i => ?_, fun i => ?_⟩
    · have hr' : r < (p ++ [v]).length := by simp; omega
      have := h r hr' i
      simpa [List.getElem_append_left hr] using this
    · have hl : p.length < (p ++ [v]).length := by simp
      have := h p.length hl i
      simpa [List.getElem_append_right (Nat.le_refl p.length)] using this
  · rintro ⟨hp, hv⟩ r hr i
    simp only [List.length_append, List.length_singleton] at hr
    cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hr) with
    | inl hlt =>
      rw [List.getElem_append_left hlt]
      exact hp r hlt i
    | inr heq =>
      subst heq
      rw [List.getElem_append_right (Nat.le_refl p.length)]
      simpa using hv i

/-- Every finite tuple of `Bool`s of length `k` can be enumerated by `allFinBools k`. -/
def allFinBools : (k : Nat) → List (Fin k → Bool)
  | 0 => [fun i => Fin.elim0 i]
  | k + 1 =>
    let prev := allFinBools k
    let ext (b : Bool) (f : Fin k → Bool) : Fin (k + 1) → Bool :=
      fun i => if h : i.val < k then f ⟨i.val, h⟩ else b
    prev.map (ext false) ++ prev.map (ext true)

theorem mem_allFinBools (k : Nat) (v : Fin k → Bool) : v ∈ allFinBools k := by
  induction k with
  | zero =>
    simp only [allFinBools, List.mem_singleton]
    funext i; exact Fin.elim0 i
  | succ k ih =>
    let v' : Fin k → Bool := fun i => v ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    have hv' := ih v'
    have heq : (fun (i : Fin (k + 1)) =>
        if h : i.val < k then v' ⟨i.val, h⟩ else v ⟨k, Nat.lt_succ_self k⟩) = v := by
      funext i
      by_cases h : i.val < k
      · simp [h, v']
      · have hi : i = ⟨k, Nat.lt_succ_self k⟩ := by
          apply Fin.ext
          change i.val = k
          have := i.isLt
          omega
        simp [hi]
    simp only [allFinBools, List.mem_append, List.mem_map]
    cases hb : v ⟨k, Nat.lt_succ_self k⟩ with
    | false =>
      left
      refine ⟨v', hv', ?_⟩
      rw [← hb]; exact heq
    | true =>
      right
      refine ⟨v', hv', ?_⟩
      rw [← hb]; exact heq

/-- Compactness of `Fin k -> Cantor` for open covers of the form `{(U n)^k : n >= N, A n}`. -/
theorem compact_fin_power (k : Nat) (A : Nat → Prop) (N : Nat)
    (hcov : ∀ z : Fin k → Cantor, ∃ n ≥ N, A n ∧ ∀ i : Fin k, U n (z i)) :
    ∃ M > N, ∀ z : Fin k → Cantor, ∃ n, N ≤ n ∧ n < M ∧ A n ∧ ∀ i : Fin k, U n (z i) := by
  apply Classical.byContradiction
  intro hnone
  let Uncovered (p : List (Fin k → Bool)) : Prop :=
    ∀ M : Nat, ∃ z : Fin k → Cantor, prodCyl p z ∧
      ∀ n, N ≤ n → n < M → A n → ¬ ∀ i : Fin k, U n (z i)
  have hnil : Uncovered [] := by
    intro M
    apply Classical.byContradiction
    intro hall
    apply hnone
    refine ⟨max M (N + 1), by omega, fun z => ?_⟩
    apply Classical.byContradiction
    intro hnot
    apply hall
    refine ⟨z, prodCyl_nil z, fun n hn1 hn2 han hzu => ?_⟩
    exact hnot ⟨n, hn1, by omega, han, hzu⟩
  have hsplit : ∀ p, Uncovered p → ∃ v : Fin k → Bool, Uncovered (p ++ [v]) := by
    intro p hp
    apply Classical.byContradiction
    intro hno
    have hexM : ∀ (L : List (Fin k → Bool)),
        ∃ M : Nat, ∀ v ∈ L, ∀ z : Fin k → Cantor, prodCyl (p ++ [v]) z →
          ∃ n, N ≤ n ∧ n < M ∧ A n ∧ ∀ i, U n (z i) := by
      intro L
      induction L with
      | nil => exact ⟨0, fun _ h => by cases h⟩
      | cons v rest ih =>
        obtain ⟨M₁, hM₁⟩ := ih
        have hv : ∃ M₂, ∀ z, prodCyl (p ++ [v]) z →
            ∃ n, N ≤ n ∧ n < M₂ ∧ A n ∧ ∀ i, U n (z i) := by
          apply Classical.byContradiction
          intro hbad
          apply hno
          refine ⟨v, fun M₂ => ?_⟩
          apply Classical.byContradiction
          intro hgood
          apply hbad
          refine ⟨M₂, fun z hz => ?_⟩
          apply Classical.byContradiction
          intro hnotz
          apply hgood
          refine ⟨z, hz, fun n hn1 hn2 han hzu => hnotz ⟨n, hn1, hn2, han, hzu⟩⟩
        obtain ⟨M₂, hM₂⟩ := hv
        refine ⟨max M₁ M₂, fun w hw z hz => ?_⟩
        cases hw with
        | head =>
          obtain ⟨n, h1, h2, h3, h4⟩ := hM₂ z hz
          exact ⟨n, h1, by omega, h3, h4⟩
        | tail _ hrest =>
          obtain ⟨n, h1, h2, h3, h4⟩ := hM₁ w hrest z hz
          exact ⟨n, h1, by omega, h3, h4⟩
    obtain ⟨M, hM⟩ := hexM (allFinBools k)
    obtain ⟨z, hz, hz_bad⟩ := hp M
    let v : Fin k → Bool := fun i => z i p.length
    have hzv : prodCyl (p ++ [v]) z := prodCyl_append.mpr ⟨hz, fun _ => rfl⟩
    obtain ⟨n, h1, h2, h3, h4⟩ := hM v (mem_allFinBools k v) z hzv
    exact hz_bad n h1 h2 h3 h4
  let Node := { p : List (Fin k → Bool) // Uncovered p }
  let stepNode : Node → Node := fun nd =>
    let hex := hsplit nd.1 nd.2
    ⟨nd.1 ++ [Classical.choose hex], Classical.choose_spec hex⟩
  let branch : Nat → Node := Nat.rec ⟨[], hnil⟩ (fun _ prev => stepNode prev)
  have hbranch_len : ∀ r, (branch r).1.length = r := by
    intro r
    induction r with
    | zero => rfl
    | succ r ih => simp [branch, stepNode, ih]
  have hbranch_pref : ∀ r₁ r₂, r₁ ≤ r₂ → ∀ j (hj₁ : j < (branch r₁).1.length) (hj₂ : j < (branch r₂).1.length),
      (branch r₂).1[j]'hj₂ = (branch r₁).1[j]'hj₁ := by
    intro r₁ r₂ hle
    induction r₂ with
    | zero =>
      intro j hj₁ _
      have hr : r₁ = 0 := by omega
      subst hr
      rfl
    | succ r₂ ih =>
      intro j hj₁ hj₂
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt =>
        have hstep : (branch (r₂ + 1)).1 = (branch r₂).1 ++ [Classical.choose (hsplit (branch r₂).1 (branch r₂).2)] := rfl
        have hj2 : j < (branch r₂).1.length := by
          have h1 := hbranch_len r₁
          have h2 := hbranch_len r₂
          omega
        have hget : ∀ (l : List (Fin k → Bool)) (v : Fin k → Bool) (h : j < (l ++ [v]).length) (hl : j < l.length),
            (l ++ [v])[j]'h = l[j]'hl := fun l v _ hl => List.getElem_append_left hl
        have heq_step : (branch (r₂ + 1)).1[j]'hj₂ = (branch r₂).1[j]'hj2 := by
          exact hget (branch r₂).1 (Classical.choose (hsplit (branch r₂).1 (branch r₂).2)) hj₂ hj2
        rw [heq_step]
        exact ih (Nat.le_of_lt_succ hlt) j hj₁ hj2
      | inr heq => subst heq; rfl
  let z_lim : Fin k → Cantor := fun i r =>
    ((branch (r + 1)).1[r]'(by have := hbranch_len (r + 1); omega)) i
  have hz_lim_cyl : ∀ r, prodCyl (branch r).1 z_lim := by
    intro r j hj i
    simp only [z_lim]
    have hj_len : j < r := by have := hbranch_len r; omega
    have hj1 : j < (branch (j + 1)).1.length := by have := hbranch_len (j + 1); omega
    have hpeq := hbranch_pref (j + 1) r (by omega) j hj1 hj
    exact congrFun hpeq.symm i
  obtain ⟨n, hnN, han, hcov_z⟩ := hcov z_lim
  let d := (nthCode n).d
  obtain ⟨z, hz_cyl, hz_bad⟩ := (branch d).2 (n + 1)
  apply hz_bad n hnN (Nat.lt_succ_self n) han
  intro i
  have hagree : ∀ j < d, z i j = z_lim i j := by
    intro j hj
    have hj' : j < (branch d).1.length := by rw [hbranch_len]; exact hj
    rw [hz_cyl j hj' i, hz_lim_cyl d j hj' i]
  exact (evalClopen_depends (nthCode n) hagree).mpr (hcov_z i)

/-! ### Section 6: Transfinite recursion under CH producing a linear refinement -/

/-- A subset `A` of `Nat` indexes a large omega-cover of `Cantor`. -/
def IsLargeOmega (A : Nat → Prop) : Prop :=
  ∀ (k : Nat) (z : Fin k → Cantor) (N : Nat), ∃ n ≥ N, A n ∧ ∀ i : Fin k, U n (z i)

theorem IsLargeOmega.infinite {A : Nat → Prop} (h : IsLargeOmega A) : IsInfinite A := by
  intro N
  obtain ⟨n, hn, han, _⟩ := h 0 (fun i => Fin.elim0 i) N
  exact ⟨n, hn, han⟩

theorem IsLargeOmega.inter_point {A : Nat → Prop} (h : IsLargeOmega A) (x : Cantor) :
    IsLargeOmega (fun n => A n ∧ U n x) := by
  intro k z N
  let z' : Fin (k + 1) → Cantor := fun i =>
    if hi : i.val < k then z ⟨i.val, hi⟩ else x
  obtain ⟨n, hn, han, hcov⟩ := h (k + 1) z' N
  refine ⟨n, hn, ⟨han, ?_⟩, ?_⟩
  · have := hcov ⟨k, Nat.lt_succ_self k⟩
    simpa [z'] using this
  · intro i
    have := hcov ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
    simpa [z', i.isLt] using this

theorem IsLargeOmega.of_almostSubset {A B : Nat → Prop} (hA : IsLargeOmega A)
    (hAB : AlmostSubset A B) : IsLargeOmega B := by
  obtain ⟨N₀, hN₀⟩ := hAB
  intro k z N
  obtain ⟨n, hn, han, hcov⟩ := hA k z (max N N₀)
  exact ⟨n, by omega, hN₀ n (by omega) han, hcov⟩

theorem univ_isLargeOmega : IsLargeOmega (fun _ => True) := by
  intro k z N
  let S : List Cantor := List.ofFn z
  obtain ⟨n, hn, hcov⟩ := U_isLargeOmegaCover S N
  refine ⟨n, hn, trivial, fun i => hcov (z i) ?_⟩
  exact List.mem_ofFn.mpr ⟨i, rfl⟩

/-- Diagonalization of a countable chain of large omega-covers into a single large omega-cover
    that is almost-contained in every member of the chain. -/
theorem diagonalize_countable_chain
    (F : Nat → (Nat → Prop))
    (hF_omega : ∀ j, IsLargeOmega (F j))
    (hF_chain : ∀ j₁ j₂, AlmostSubset (F j₁) (F j₂) ∨ AlmostSubset (F j₂) (F j₁)) :
    ∃ B : Nat → Prop, IsLargeOmega B ∧ ∀ j, AlmostSubset B (F j) := by
  let C (k : Nat) (n : Nat) : Prop := ∀ j < k, F j n
  have hC_omega : ∀ k, IsLargeOmega (C k) := by
    intro k
    induction k with
    | zero =>
      intro m z N
      obtain ⟨n, hn, _, hcov⟩ := univ_isLargeOmega m z N
      exact ⟨n, hn, fun _ h => by omega, hcov⟩
    | succ k _ =>
      have hmin_exists : ∀ m, ∃ j₀ ≤ m, ∀ j ≤ m, AlmostSubset (F j₀) (F j) := by
        intro m
        induction m with
        | zero =>
          exact ⟨0, Nat.le_refl 0, fun j hj => ⟨0, fun _ _ h => by
            have : j = 0 := by omega
            subst this; exact h⟩⟩
        | succ m ihm =>
          obtain ⟨j₀, hj₀le, hj₀⟩ := ihm
          cases hF_chain j₀ (m + 1) with
          | inl hle =>
            refine ⟨j₀, Nat.le_succ_of_le hj₀le, fun j hj => ?_⟩
            cases Nat.lt_or_eq_of_le hj with
            | inl hlt => exact hj₀ j (Nat.le_of_lt_succ hlt)
            | inr heq => subst heq; exact hle
          | inr hge =>
            refine ⟨m + 1, Nat.le_refl _, fun j hj => ?_⟩
            cases Nat.lt_or_eq_of_le hj with
            | inl hlt =>
              obtain ⟨N₁, hN₁⟩ := hge
              obtain ⟨N₂, hN₂⟩ := hj₀ j (Nat.le_of_lt_succ hlt)
              exact ⟨max N₁ N₂, fun n hn h => hN₂ n (by omega) (hN₁ n (by omega) h)⟩
            | inr heq => subst heq; exact ⟨0, fun _ _ h => h⟩
      obtain ⟨j₀, _, hj₀⟩ := hmin_exists k
      have hfin_inter : ∀ m, (∀ j < m, AlmostSubset (F j₀) (F j)) → AlmostSubset (F j₀) (C m) := by
        intro m hm
        induction m with
        | zero => exact ⟨0, fun _ _ _ _ hj => by omega⟩
        | succ m ihm =>
          obtain ⟨N₁, hN₁⟩ := ihm (fun j hj => hm j (Nat.lt_succ_of_lt hj))
          obtain ⟨N₂, hN₂⟩ := hm m (Nat.lt_succ_self m)
          refine ⟨max N₁ N₂, fun n hn h j hj => ?_⟩
          cases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with
          | inl hlt => exact hN₁ n (by omega) h j hlt
          | inr heq => subst heq; exact hN₂ n (by omega) h
      have hsub := hfin_inter (k + 1) (fun j hj => hj₀ j (Nat.le_of_lt_succ hj))
      exact (hF_omega j₀).of_almostSubset hsub
  let nextM (k prevM : Nat) : Nat :=
    Classical.choose (compact_fin_power (k + 1) (C (k + 1)) prevM (fun z => hC_omega (k + 1) (k + 1) z prevM))
  have nextM_spec (k prevM : Nat) :
      nextM k prevM > prevM ∧
      ∀ z : Fin (k + 1) → Cantor, ∃ n, prevM ≤ n ∧ n < nextM k prevM ∧ C (k + 1) n ∧ ∀ i, U n (z i) :=
    Classical.choose_spec (compact_fin_power (k + 1) (C (k + 1)) prevM (fun z => hC_omega (k + 1) (k + 1) z prevM))
  let M : Nat → Nat := Nat.rec 0 (fun k prev => nextM k prev)
  have hM_step : ∀ k, M k < M (k + 1) := fun k => (nextM_spec k (M k)).1
  have hM_ge : ∀ k, k ≤ M k := by
    intro k
    induction k with
    | zero => exact Nat.le_refl 0
    | succ k ih => have := hM_step k; omega
  have hM_mono : ∀ a b, a ≤ b → M a ≤ M b := by
    intro a b hle
    induction b with
    | zero =>
      have ha0 : a = 0 := by omega
      subst ha0
      exact Nat.le_refl _
    | succ b ih =>
      cases Nat.lt_or_eq_of_le hle with
      | inl hlt => have := ih (Nat.le_of_lt_succ hlt); have := hM_step b; omega
      | inr heq => subst heq; exact Nat.le_refl _
  let B (n : Nat) : Prop := ∃ k : Nat, M k ≤ n ∧ n < M (k + 1) ∧ C (k + 1) n
  refine ⟨B, ?_, ?_⟩
  · intro m z N
    let k := max m N
    let z' : Fin (k + 1) → Cantor := fun i =>
      if hi : i.val < m then z ⟨i.val, hi⟩ else (fun _ => false)
    obtain ⟨n, hn1, hn2, hcn, hcov⟩ := (nextM_spec k (M k)).2 z'
    have hMk : N ≤ M k := Nat.le_trans (Nat.le_max_right m N) (hM_ge k)
    refine ⟨n, Nat.le_trans hMk hn1, ⟨k, hn1, hn2, hcn⟩, fun i => ?_⟩
    have hi : i.val < k + 1 := by have := i.isLt; omega
    have := hcov ⟨i.val, hi⟩
    simpa [z', i.isLt] using this
  · intro j
    refine ⟨M j, fun n hn hBn => ?_⟩
    obtain ⟨k, _, hMk1, hCk⟩ := hBn
    have hjk : j < k + 1 := by
      apply Classical.byContradiction
      intro hge
      have hkle : k + 1 ≤ j := by omega
      have hMle := hM_mono (k + 1) j hkle
      omega
    exact hCk j hjk

/-- Main Theorem: Assuming the Continuum Hypothesis, the Cantor space `2^N` does NOT satisfy
    the selection principle `(T* choose Gamma)`. -/
theorem cantor_not_tau_star_gamma_of_CH :
    ContinuumHypothesis → ¬ CantorSatisfiesTauStarGamma := by
  intro hCH hSat
  obtain ⟨lt, hwf, htrich, _, _, hcount⟩ := hCH
  let stepFn (x : Cantor) (prev : ∀ y, lt y x → (Nat → Prop)) : Nat → Prop :=
    if h : (∃ y, lt y x) ∧
           (∀ y (hy : lt y x), IsLargeOmega (prev y hy)) ∧
           (∀ y₁ (h₁ : lt y₁ x) y₂ (h₂ : lt y₂ x),
             AlmostSubset (prev y₁ h₁) (prev y₂ h₂) ∨ AlmostSubset (prev y₂ h₂) (prev y₁ h₁)) then
      let y₀ := Classical.choose h.1
      let hy₀ := Classical.choose_spec h.1
      let f := Classical.choose (hcount x)
      let g : Nat → { y : Cantor // lt y x } :=
        fun j => if hj : lt (f j) x then ⟨f j, hj⟩ else ⟨y₀, hy₀⟩
      let F : Nat → (Nat → Prop) := fun j => prev (g j).1 (g j).2
      let hdiag := diagonalize_countable_chain F
        (fun j => h.2.1 (g j).1 (g j).2)
        (fun j₁ j₂ => h.2.2 (g j₁).1 (g j₁).2 (g j₂).1 (g j₂).2)
      let B := Classical.choose hdiag
      fun n => B n ∧ U n x
    else
      fun n => True ∧ U n x
  let A : Cantor → (Nat → Prop) := hwf.fix stepFn
  have hA_eq : ∀ x, A x = stepFn x (fun y _ => A y) := fun x => hwf.fix_eq stepFn x
  have hA_prop : ∀ x, IsLargeOmega (A x) ∧ (∀ n, A x n → U n x) ∧ (∀ y, lt y x → AlmostSubset (A x) (A y)) := by
    intro x
    induction x using hwf.induction with
    | h x ih =>
      rw [hA_eq x]
      simp only [stepFn]
      by_cases hempty : ∃ y, lt y x
      · have hcond : (∃ y, lt y x) ∧
            (∀ y (_ : lt y x), IsLargeOmega (A y)) ∧
            (∀ y₁ (_ : lt y₁ x) y₂ (_ : lt y₂ x),
              AlmostSubset (A y₁) (A y₂) ∨ AlmostSubset (A y₂) (A y₁)) := by
          refine ⟨hempty, fun y hy => (ih y hy).1, fun y₁ h₁ y₂ h₂ => ?_⟩
          cases htrich y₁ y₂ with
          | inl h12 => exact Or.inr ((ih y₂ h₂).2.2 y₁ h12)
          | inr hge =>
            cases hge with
            | inl heq => subst heq; exact Or.inl ⟨0, fun _ _ h => h⟩
            | inr h21 => exact Or.inl ((ih y₁ h₁).2.2 y₂ h21)
        rw [dite_eq_left_of_eq_true (eq_true hcond)]
        let y₀ := Classical.choose hcond.1
        let hy₀ := Classical.choose_spec hcond.1
        let f := Classical.choose (hcount x)
        have hf : ∀ y, lt y x → ∃ j, f j = y := Classical.choose_spec (hcount x)
        let g : Nat → { y : Cantor // lt y x } :=
          fun j => if hj : lt (f j) x then ⟨f j, hj⟩ else ⟨y₀, hy₀⟩
        let F : Nat → (Nat → Prop) := fun j => A (g j).1
        let hdiag := diagonalize_countable_chain F
          (fun j => hcond.2.1 (g j).1 (g j).2)
          (fun j₁ j₂ => hcond.2.2 (g j₁).1 (g j₁).2 (g j₂).1 (g j₂).2)
        let B := Classical.choose hdiag
        have hB := Classical.choose_spec hdiag
        refine ⟨hB.1.inter_point x, fun _ h => h.2, fun y hy => ?_⟩
        obtain ⟨j, hj⟩ := hf y hy
        have hgj : (g j).1 = y := by
          show (if h : lt (f j) x then (⟨f j, h⟩ : { y : Cantor // lt y x }) else ⟨y₀, hy₀⟩).1 = y
          have hfj : lt (f j) x := by rw [hj]; exact hy
          rw [dite_eq_left_of_eq_true (eq_true hfj)]
          exact hj
        have hsub : AlmostSubset B (A y) := by
          have := hB.2 j
          simpa only [F, hgj] using this
        obtain ⟨N, hN⟩ := hsub
        exact ⟨N, fun n hn h => hN n hn h.1⟩
      · have hnotcond : ¬ ((∃ y, lt y x) ∧
            (∀ y (_ : lt y x), IsLargeOmega (A y)) ∧
            (∀ y₁ (_ : lt y₁ x) y₂ (_ : lt y₂ x),
              AlmostSubset (A y₁) (A y₂) ∨ AlmostSubset (A y₂) (A y₁))) :=
          fun hc => hempty hc.1
        rw [dite_eq_right_of_eq_false (eq_false hnotcond)]
        refine ⟨univ_isLargeOmega.inter_point x, fun _ h => h.2, fun y hy => absurd ⟨y, hy⟩ hempty⟩
  have hTauStar : IsTauStarCover U := by
    refine ⟨U_isLargeCover, ?_⟩
    let refine : (Nat → Prop) → (Nat → Prop) := fun y =>
      if h : ∃ x : Cantor, y = fun n => U n x then A (Classical.choose h) else y
    refine ⟨refine, ?_, ?_⟩
    · intro y hy
      show IsInfinite (if h : ∃ x, y = fun n => U n x then A (Classical.choose h) else y) ∧
           ∀ n, (if h : ∃ x, y = fun n => U n x then A (Classical.choose h) else y) n → y n
      rw [dite_eq_left_of_eq_true (eq_true hy)]
      let x := Classical.choose hy
      have hx : y = fun n => U n x := Classical.choose_spec hy
      refine ⟨(hA_prop x).1.infinite, fun n hn => ?_⟩
      rw [hx]
      exact (hA_prop x).2.1 n hn
    · intro y₁ y₂ hy₁ hy₂
      show AlmostSubset (if h : ∃ x, y₁ = fun n => U n x then A (Classical.choose h) else y₁)
                        (if h : ∃ x, y₂ = fun n => U n x then A (Classical.choose h) else y₂) ∨
           AlmostSubset (if h : ∃ x, y₂ = fun n => U n x then A (Classical.choose h) else y₂)
                        (if h : ∃ x, y₁ = fun n => U n x then A (Classical.choose h) else y₁)
      rw [dite_eq_left_of_eq_true (eq_true hy₁), dite_eq_left_of_eq_true (eq_true hy₂)]
      cases htrich (Classical.choose hy₁) (Classical.choose hy₂) with
      | inl h12 => exact Or.inr ((hA_prop (Classical.choose hy₂)).2.2 (Classical.choose hy₁) h12)
      | inr hge =>
        cases hge with
        | inl heq =>
          rw [heq]
          exact Or.inl ⟨0, fun _ _ h => h⟩
        | inr h21 => exact Or.inl ((hA_prop (Classical.choose hy₁)).2.2 (Classical.choose hy₂) h21)
  exact U_not_hasGammaSubcover (hSat U hTauStar)

end CantorTauStarGamma

#print axioms CantorTauStarGamma.U_isNontrivialOpenCover
#print axioms CantorTauStarGamma.U_isLargeCover
#print axioms CantorTauStarGamma.U_not_hasGammaSubcover
#print axioms CantorTauStarGamma.compact_fin_power
#print axioms CantorTauStarGamma.diagonalize_countable_chain
#print axioms CantorTauStarGamma.cantor_not_tau_star_gamma_of_CH
