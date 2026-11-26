import Mathlib.Analysis.Real.Cardinality
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! Two-token robust preferences and the symmetric smooth mechanism. A real number in
the unit interval is the mass on token A. The other mass is its complement. -/
noncomputable section
namespace TokenAuction

open Set

abbrev Bid := {x : ℝ // 0 ≤ x}

def Prefer (p x y : ℝ) : Prop := (p ≤ x ∧ x ≤ y) ∨ (y ≤ x ∧ x ≤ p)

theorem prefer_token_formula (p x y : ℝ) :
    Prefer p x y ↔ |x-p| ≤ |y-p| ∧ 0 ≤ (x-p)*(y-p) := by
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · rw [abs_of_nonneg (sub_nonneg.mpr a), abs_of_nonneg (sub_nonneg.mpr (a.trans b))]
      exact ⟨by linarith, mul_nonneg (by linarith) (by linarith)⟩
    · rw [abs_of_nonpos (sub_nonpos.mpr b), abs_of_nonpos (sub_nonpos.mpr (a.trans b))]
      exact ⟨by linarith, mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)⟩
  · rintro ⟨h,s⟩
    rcases (mul_nonneg_iff.mp s) with ⟨hx,hy⟩ | ⟨hx,hy⟩
    · rw [abs_of_nonneg hx, abs_of_nonneg hy] at h
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [abs_of_nonpos hx, abs_of_nonpos hy] at h
      exact Or.inr ⟨by linarith, by linarith⟩

theorem prefer_complement (p x y : ℝ) : Prefer (1-p) (1-x) (1-y) ↔ Prefer p x y := by
  unfold Prefer
  constructor <;> rintro (⟨a,b⟩ | ⟨a,b⟩)
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith

theorem prefer_closed (p : ℝ) : IsClosed {z : ℝ × ℝ | Prefer p z.1 z.2} :=
  ((isClosed_le continuous_const continuous_fst).inter
    (isClosed_le continuous_fst continuous_snd)).union
    ((isClosed_le continuous_snd continuous_fst).inter (isClosed_le continuous_fst continuous_const))

theorem prefer_antisymm {p x y : ℝ} (h : Prefer p x y) (k : Prefer p y x) : x = y := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k with ⟨c,d⟩ | ⟨c,d⟩ <;> linarith

theorem prefer_refl (p x : ℝ) : Prefer p x x := by
  rcases le_total p x with h | h
  · exact Or.inl ⟨h,le_rfl⟩
  · exact Or.inr ⟨le_rfl,h⟩

theorem prefer_trans {p x y z : ℝ} (h : Prefer p x y) (k : Prefer p y z) : Prefer p x z := by
  rcases h with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases k with ⟨c,d⟩ | ⟨c,d⟩
  · left; constructor <;> linarith
  · right; constructor <;> linarith
  · left; constructor <;> linarith
  · right; constructor <;> linarith

def score (b : ℝ) := b/(1+b)^2
def share (b c : ℝ) := 1/2 + score b - score c
def mix (p r u : ℝ) := r + u*(p-r)
def allocation (p r b c : ℝ) := mix p r (share b c)
def payment (p r b c : ℝ) := (p-r)^2 * score b / (1+c)

theorem score_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ score x ∧ score x ≤ 1/4 := by
  have hd : 0 < (1+x)^2 := by positivity
  exact ⟨div_nonneg hx hd.le, (div_le_iff₀ hd).2 (by nlinarith [sq_nonneg (1-x)])⟩

theorem share_bounds {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) :
    1/4 ≤ share b c ∧ share b c ≤ 3/4 := by
  obtain ⟨a,a'⟩ := score_bounds hb
  obtain ⟨e,e'⟩ := score_bounds hc
  unfold share
  constructor <;> linarith

theorem allocation_valid {p r b c : ℝ} (hp : p ∈ Icc 0 1) (hr : r ∈ Icc 0 1)
    (hb : 0 ≤ b) (hc : 0 ≤ c) : allocation p r b c ∈ Icc 0 1 := by
  obtain ⟨h,h'⟩ := share_bounds hb hc
  obtain ⟨p0,p1⟩ := hp
  obtain ⟨r0,r1⟩ := hr
  have u : 0 ≤ share b c := by linarith
  have v : 0 ≤ 1-share b c := by linarith
  unfold allocation mix
  constructor
  · nlinarith only [mul_nonneg u p0, mul_nonneg v r0]
  · nlinarith only [mul_nonneg u (sub_nonneg.mpr p1), mul_nonneg v (sub_nonneg.mpr r1)]

theorem allocation_swap (p r b c : ℝ) : allocation p r b c = allocation r p c b := by
  unfold allocation mix share
  ring

private theorem prefer_mix {p r u v : ℝ} (hu : u ≤ 1) (hv : v ≤ 1) :
    Prefer p (mix p r u) (mix p r v) ↔ p = r ∨ v ≤ u := by
  rcases lt_trichotomy p r with h | h | h
  · have a : p ≤ mix p r u := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le)]
    have b : p ≤ mix p r v := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h.le)]
    have eqv : Prefer p (mix p r u) (mix p r v) ↔ mix p r u ≤ mix p r v := by
      constructor
      · rintro (⟨_,w⟩ | ⟨_,w⟩)
        · exact w
        · exact w.trans b
      · exact fun w => Or.inl ⟨a,w⟩
    rw [eqv, or_iff_right h.ne]
    simpa only [mix, add_le_add_iff_left] using (mul_le_mul_right_of_neg (sub_neg.mpr h) : u*(p-r) ≤ v*(p-r) ↔ v ≤ u)
  · subst r; simp [mix, prefer_refl]
  · have a : mix p r u ≤ p := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr h.le)]
    have b : mix p r v ≤ p := by unfold mix; nlinarith [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr h.le)]
    have eqv : Prefer p (mix p r u) (mix p r v) ↔ mix p r v ≤ mix p r u := by
      constructor
      · rintro (⟨w,_⟩ | ⟨w,_⟩)
        · exact b.trans w
        · exact w
      · exact fun w => Or.inr ⟨w,a⟩
    rw [eqv, or_iff_right h.ne']
    simpa only [mix, add_le_add_iff_left] using (mul_le_mul_iff_left₀ (sub_pos.mpr h) : v*(p-r) ≤ u*(p-r) ↔ v ≤ u)

theorem prefer_allocation {p r b b' c : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc : 0 ≤ c) :
    Prefer p (allocation p r b c) (allocation p r b' c) ↔ p = r ∨ score b' ≤ score b := by
  have u := (share_bounds hb hc).2
  have v := (share_bounds hb' hc).2
  rw [allocation, allocation, prefer_mix (by linarith : share b c ≤ 1) (by linarith : share b' c ≤ 1)]
  simp [share]

theorem payment_preference {p r b b' c : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc : 0 ≤ c) :
    payment p r b' c ≤ payment p r b c ↔ Prefer p (allocation p r b c) (allocation p r b' c) := by
  rw [prefer_allocation hb hb' hc]
  by_cases h : p = r
  · simp [payment,h]
  · simp [payment, div_le_div_iff_of_pos_right (by linarith : 0 < 1+c), h,
      mul_le_mul_iff_right₀ (sq_pos_of_ne_zero (sub_ne_zero.mpr h))]

theorem consistent {p r b b' c : ℝ} (hb : 0 ≤ b) (hb' : 0 ≤ b') (hc : 0 ≤ c)
    (h : Prefer p (allocation p r b c) (allocation p r b' c)) :
    ∀ c' : ℝ, 0 ≤ c' → Prefer p (allocation p r b c') (allocation p r b' c') :=
  fun _ hc' => (prefer_allocation hb hb' hc').2 ((prefer_allocation hb hb' hc).1 h)

theorem continuous_score_bid : Continuous (fun b : Bid => score b) :=
  continuous_subtype_val.div ((continuous_const.add continuous_subtype_val).pow 2)
    (fun b => pow_ne_zero _ (by linarith [b.property]))

theorem allocation_measurable (p r : ℝ) :
    Measurable (fun z : Bid × Bid => allocation p r z.1 z.2) := by
  apply Continuous.measurable
  exact continuous_const.add (((continuous_const.add (continuous_score_bid.comp continuous_fst)).sub
    (continuous_score_bid.comp continuous_snd)).mul continuous_const)

theorem smooth_on_bids {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (p r : ℝ) :
    ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => allocation p r z.1 z.2) (b,c) ∧
    ContDiffAt ℝ ⊤ (fun z : ℝ × ℝ => payment p r z.1 z.2) (b,c) := by
  unfold allocation mix share payment score
  constructor <;> fun_prop (disch := first | positivity | simp_all | linarith)

end TokenAuction
