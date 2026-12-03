module

public import BoundedThreeReturn
import all BoundedThreeReturn
import all BoundedThreeReturnCharts
import all BoundedThreeReturnPolynomial
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic

namespace ThreeCubesResearch.BoundedThreeReturnParity
open BoundedThreeReturnPolynomial BoundedThreeReturnCharts

set_option maxRecDepth 100000
set_option maxHeartbeats 1600000
set_option exponentiation.threshold 600

-- Coefficients of p(s+4T).
private def shift (s : ℤ) : List ℤ → List ℤ
  | [] => []
  | a::as => plus [a] (times [s,4] (shift s as))

private theorem eval_shift (s t : ℤ) (f : List ℤ) :
    eval t (shift s f) = eval (s+4*t) f := by
  induction f with
  | nil => rfl
  | cons a as ih =>
    simp only [shift,eval_plus,eval_times,eval,ih]
    ring

private theorem eval_dvd (m t : ℤ) {p : List ℤ}
    (h : p.all (fun v => v%m == 0)) : m ∣ eval t p := by
  induction p with
  | nil => simp [eval]
  | cons a as ih =>
    simp at h
    exact dvd_add h.1 (dvd_mul_of_dvd_right (ih (by simpa using h.2)) t)

-- The denominator is 2^22 modulo 2^23, and the numerators are 0 modulo 2^22.
private def ParityChart (s : ℤ) (d a b c : List ℤ) : Prop :=
  let ds := shift s d
  (ds.headD 0)%8388608=4194304 ∧ ds.tail.all (fun v => v%8388608==0) ∧
    (shift s a).all (fun v => v%4194304==0) ∧
    (shift s b).all (fun v => v%4194304==0) ∧ (shift s c).all (fun v => v%4194304==0)

private theorem denominator_mod {ds : List ℤ} (t : ℤ)
    (h₀ : (ds.headD 0)%8388608=4194304) (h₁ : ds.tail.all (fun v => v%8388608==0)) :
    eval t ds % 8388608 = 4194304 := by
  cases ds with
  | nil => norm_num at h₀
  | cons v vs =>
    change v%8388608=4194304 at h₀
    obtain ⟨j,hj⟩ := eval_dvd 8388608 t h₁
    change (v+t*eval t vs)%8388608=4194304
    change eval t vs=8388608*j at hj
    rw [hj,show v+t*(8388608*j)=v+(t*j)*8388608 by ring,Int.add_mul_emod_self_right,h₀]

private theorem parity_values (s t : ℤ) {d a b c : List ℤ} (hp : ParityChart s d a b c) :
    eval (s+4*t) d%8388608=4194304 ∧ 4194304∣eval (s+4*t) a ∧
    4194304∣eval (s+4*t) b ∧ 4194304∣eval (s+4*t) c := by
  obtain ⟨h₀,h₁,ha,hb,hc⟩ := hp
  simpa only [eval_shift] using And.intro (denominator_mod t h₀ h₁)
    (And.intro (eval_dvd _ t ha) (And.intro (eval_dvd _ t hb) (eval_dvd _ t hc)))

private def BothAt (k : ℤ) (H : ℕ) : Prop :=
  ∃ D a b c : ℤ, ¬(2:ℤ)∣D ∧ ¬(3:ℤ)∣D ∧ a^3+b^3+c^3=D^3*(3*k) ∧
    D.natAbs≤10^352*H^23 ∧ a.natAbs≤10^352*H^24 ∧ b.natAbs≤10^352*H^24 ∧ c.natAbs≤10^352*H^24

private theorem unscale_bound {v w : ℤ} {H : ℕ} (he : v=4194304*w) (h : v.natAbs≤H) :
    w.natAbs≤H := by
  rw [he,Int.natAbs_mul] at h
  exact (Nat.le_mul_of_pos_left w.natAbs (by decide : 0 < (4194304:ℤ).natAbs)).trans h

private theorem use_both {r m s : ℤ} {d a b c : List ℤ} (hc : Chart r m d a b c)
    (hp : ParityChart s d a b c) (t : ℤ) (ht : t%4=s) : BothAt (r+m*t) (1+t.natAbs) := by
  obtain ⟨hd3,eqn,hD,hA,hB,hC⟩ := use_chart hc t
  have ht' : s+4*(t/4)=t := by omega
  obtain ⟨hd2,⟨A,hA'⟩,⟨B,hB'⟩,⟨C,hC'⟩⟩ := parity_values s (t/4) hp
  rw [ht'] at hd2 hA' hB' hC'
  let D := eval t d / 4194304
  have hD' : eval t d=4194304*D := by dsimp [D]; omega
  have h2 : ¬(2:ℤ)∣D := by dsimp [D]; omega
  have h3 : ¬(3:ℤ)∣D := fun h => hd3 (hD' ▸ dvd_mul_of_dvd_right h _)
  rw [hA',hB',hC',hD'] at eqn
  refine ⟨D,A,B,C,h2,h3,?_,?_,?_,?_,?_⟩
  · nlinarith only [eqn]
  · exact (Int.natAbs_ediv_le_natAbs _ _).trans hD
  · exact unscale_bound hA' hA
  · exact unscale_bound hB' hB
  · exact unscale_bound hC' hC

private theorem parity4 : ParityChart 3 d4 a4 b4 c4 := by
  unfold ParityChart d4 a4 b4 c4
  decide +kernel

private theorem parity7 : ParityChart 0 d7 a7 b7 c7 := by
  unfold ParityChart d7 a7 b7 c7
  decide +kernel

private theorem parity10 : ParityChart 3 d10 a10 b10 c10 := by
  unfold ParityChart d10 a10 b10 c10
  decide +kernel

private theorem parity19 : ParityChart 0 d19 a19 b19 c19 := by
  unfold ParityChart d19 a19 b19 c19
  decide +kernel

private theorem progressions (v : ℤ) (h₃ : v%3=1) (h₂₇ : v%27≠1) (h₄ : v%4=3) :
    ∃ t : ℤ, t.natAbs≤v.natAbs ∧ BothAt v (1+t.natAbs) := by
  by_cases h4 : v%9=4
  · have hv : v=4+9*(v/9) := by omega
    have ht : (v/9)%4=3 := by omega
    exact ⟨v/9,Int.natAbs_ediv_le_natAbs _ _,by
      simpa only [← hv] using use_both valid4 parity4 (v/9) ht⟩
  by_cases h7 : v%9=7
  · have hv : v=7+9*(v/9) := by omega
    have ht : (v/9)%4=0 := by omega
    exact ⟨v/9,Int.natAbs_ediv_le_natAbs _ _,by
      simpa only [← hv] using use_both valid7 parity7 (v/9) ht⟩
  by_cases h10 : v%27=10
  · have hv : v=10+27*(v/27) := by omega
    have ht : (v/27)%4=3 := by omega
    exact ⟨v/27,Int.natAbs_ediv_le_natAbs _ _,by
      simpa only [← hv] using use_both valid10 parity10 (v/27) ht⟩
  have hv : v=19+27*(v/27) := by omega
  have ht : (v/27)%4=0 := by omega
  exact ⟨v/27,Int.natAbs_ediv_le_natAbs _ _,by
    simpa only [← hv] using use_both valid19 parity19 (v/27) ht⟩

@[expose] public def Bounded (k : ℤ) : Prop :=
  ∃ D a b c : ℤ, ¬(2:ℤ)∣D ∧ ¬(3:ℤ)∣D ∧ a^3+b^3+c^3=D^3*(3*k) ∧
    D.natAbs≤10^462*(1+k.natAbs)^23 ∧ a.natAbs≤10^462*(1+k.natAbs)^24 ∧
    b.natAbs≤10^462*(1+k.natAbs)^24 ∧ c.natAbs≤10^462*(1+k.natAbs)^24

private theorem normalized (k : ℤ) (h₃ : k%3=1) (h₂ : k%2=1) : Bounded k := by
  obtain ⟨u,hmenu,g₃,g₂₇,g₄⟩ := BoundedThreeReturn.scaling k h₃
  obtain ⟨t,ht,h⟩ := progressions (u^3*k) g₃ g₂₇ (g₄ h₂)
  obtain ⟨D,a,b,c,hd₂,hd₃,e,hD,ha,hb,hc⟩ := h
  have hu : u.natAbs≤31 ∧ ¬(2:ℤ)∣u ∧ ¬(3:ℤ)∣u := by
    rcases hmenu with h|h|h|h <;> rw [h] <;> decide
  have hu3 : u.natAbs^3≤31^3 := by gcongr; exact hu.1
  rw [Int.natAbs_mul,Int.natAbs_pow] at ht
  have ht0 : t.natAbs≤31^3*k.natAbs := ht.trans (by gcongr)
  have hsize : 1+t.natAbs≤30000*(1+k.natAbs) := by norm_num at ht0; omega
  refine ⟨D*u,a,b,c,?_,?_,by linear_combination e,?_,?_,?_,?_⟩
  · intro b
    exact ((show Prime (2:ℤ) by norm_num).dvd_mul.mp b).elim hd₂ hu.2.1
  · intro b
    exact ((show Prime (3:ℤ) by norm_num).dvd_mul.mp b).elim hd₃ hu.2.2
  · rw [Int.natAbs_mul]
    exact BoundedThreeReturn.tighten k _ _ _ 23 (by decide) hu.1 hD hsize
  · simpa using BoundedThreeReturn.tighten k _ 1 _ 24 (by decide) (by decide) ha hsize
  · simpa using BoundedThreeReturn.tighten k _ 1 _ 24 (by decide) (by decide) hb hsize
  · simpa using BoundedThreeReturn.tighten k _ 1 _ 24 (by decide) (by decide) hc hsize

/-- At every odd hard level the same bounded four-chart construction has a
common denominator relatively prime to six. -/
public theorem odd (k : ℤ) (h₂ : ¬(2:ℤ)∣k) (h₃ : ¬(3:ℤ)∣k) : Bounded k := by
  by_cases hr : k%3=1
  · exact normalized k hr (by omega)
  obtain ⟨D,a,b,c,hd₂,hd₃,e,hD,ha,hb,hc⟩ := normalized (-k) (by omega) (by omega)
  simp only [Int.natAbs_neg] at hD ha hb hc
  exact ⟨D,-a,-b,-c,hd₂,hd₃,by linear_combination -e,hD,
    by simpa using ha,by simpa using hb,by simpa using hc⟩


/-- The ordinary rational coordinates and their reduced denominators. -/
public theorem rational (k : ℤ) (h₃ : ¬(3:ℤ)∣k) :
    ∃ x y z : ℚ, x^3+y^3+z^3=3*(k:ℚ) ∧
      ∀ w ∈ [x,y,z], (¬(3:ℕ)∣w.den) ∧ (¬(2:ℤ)∣k → ¬(2:ℕ)∣w.den) ∧
        w.den≤10^462*(1+k.natAbs)^23 := by
  obtain ⟨D,a,b,c,hd₃,hd₂,h,e⟩ : ∃ D a b c : ℤ, ¬(3:ℤ)∣D ∧ (¬(2:ℤ)∣k → ¬(2:ℤ)∣D) ∧
      D.natAbs≤10^462*(1+k.natAbs)^23 ∧ a^3+b^3+c^3=D^3*(3*k) := by
    by_cases h₂ : (2:ℤ)∣k
    · obtain ⟨D,a,b,c,hd,e,hD,_⟩ := BoundedThreeReturn.hard k h₃
      exact ⟨D,a,b,c,hd,fun n => (n h₂).elim,hD,e⟩
    · obtain ⟨D,a,b,c,hd₂,hd₃,e,hD,_⟩ := odd k h₂ h₃
      exact ⟨D,a,b,c,hd₃,fun _ => hd₂,hD,e⟩
  have hd : D≠0 := fun hz => hd₃ (hz ▸ dvd_zero _)
  have hdq : (D:ℚ)≠0 := by exact_mod_cast hd
  have coord (v : ℤ) : let w := Rat.divInt v D
      (¬(3:ℕ)∣w.den) ∧ (¬(2:ℤ)∣k → ¬(2:ℕ)∣w.den) ∧ w.den≤10^462*(1+k.natAbs)^23 := by
    dsimp only
    have dv := Rat.den_dvd v D
    refine ⟨fun bad => hd₃ (dvd_trans ?_ dv), fun hk bad => hd₂ hk (dvd_trans ?_ dv),?_⟩
    · exact_mod_cast bad
    · exact_mod_cast bad
    · have hn := Int.natAbs_dvd_natAbs.mpr dv
      simp only [Int.natAbs_natCast] at hn
      exact (Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hn).trans h
  refine ⟨Rat.divInt a D,Rat.divInt b D,Rat.divInt c D,?_,?_⟩
  · simp only [Rat.divInt_eq_div,div_pow,← add_div]
    apply (div_eq_iff (pow_ne_zero 3 hdq)).mpr
    have ee : (a:ℚ)^3+(b:ℚ)^3+(c:ℚ)^3=(D:ℚ)^3*(3*(k:ℚ)) := by exact_mod_cast e
    simpa only [mul_comm] using ee
  · intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with rfl|rfl|rfl <;> apply coord

#print axioms odd
#print axioms rational
end ThreeCubesResearch.BoundedThreeReturnParity
