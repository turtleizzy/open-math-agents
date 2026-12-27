import Dec27UnscaledWild
import BinaryCubicSurjectivity
import TotalSumGoodPlaces

/-! Two unit norms with a smooth scaling direction at every prime away from 3. -/
namespace ThreeCubesResearch.Unscaled
open BinaryCubicValues TotalSumSpectralStrip

def bin {R : Type*} [CommRing R] (n a b : R) := a^3+n*b^3

abbrev Ready (p : ℕ) (n : ZMod p) : Prop :=
  ∃ a b c d : ZMod p, let x := bin n a b; let y := bin n c d; x*y*(2*x+y-2*n) ≠ 0 ∧ val n x y=n

set_option maxHeartbeats 3500000 in
set_option maxRecDepth 10000 in
private theorem small :
    (∀ n, Ready 2 n) ∧ (∀ n, Ready 5 n) ∧ (∀ n, Ready 7 n) := by
  unfold Ready
  decide +kernel

variable {p : ℕ} [Fact p.Prime]

private theorem values (hp : 11≤p) {n r : ZMod p} (hn : n≠0) (hr : r≠0) :
    ∃ a b, bin n a b=r := by
  have h3 : (3:ZMod p)≠0 := by
    intro e
    exact (Nat.not_dvd_of_pos_of_lt (by decide : 0<3) (by omega : 3<p))
      ((ZMod.natCast_eq_zero_iff 3 p).mp (by simpa using e))
  have hd : discriminant 1 0 0 n ≠ 0 := by
    rw [show discriminant 1 0 0 n= -(3:ZMod p)^3*n^2 by unfold discriminant; ring]
    exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero _ h3)) (pow_ne_zero _ hn)
  obtain ⟨a,b,e⟩ := nonsingular_surjective hp hd hr
  exact ⟨a,b,by simpa [form,bin] using e⟩

private theorem regular (hp : 11≤p) {n a b : ZMod p} (hn : n^3≠n)
    (h : cubic n a b=n) (u : a^2≠(n-a-b)^2) : Ready p n := by
  have nz : n ≠ 0 := by rintro rfl; exact hn (by simp)
  have h1 : n-a≠0 := by
    intro e
    rw [←sub_eq_zero.mp e] at h
    exact hn (by unfold cubic at h;linear_combination h)
  have h2 : n-b≠0 := by
    intro e
    rw [←sub_eq_zero.mp e] at h
    exact hn (by unfold cubic at h;linear_combination h)
  have diff : 2*(n-a)+(n-b)-2*n≠0 := by
    intro e
    exact u (by linear_combination (b-n)*e)
  obtain ⟨r,s,rs⟩ := values hp nz h1
  obtain ⟨t,v,tv⟩ := values hp nz h2
  refine ⟨r,s,t,v,?_⟩
  dsimp only
  rw [rs,tv]
  refine ⟨mul_ne_zero (mul_ne_zero h1 h2) diff,?_⟩
  unfold val
  unfold cubic at h
  linear_combination h

theorem ready (np : p≠3) (n : ZMod p) : Ready p n := by
  by_cases hp : 11≤p
  · by_cases h : n^3=n
    · by_cases e : n=0
      · subst n
        exact ⟨1,0,-1,0,by norm_num [bin,val]⟩
      obtain ⟨a,b,r⟩ := values hp e e
      refine ⟨a,b,a,b,?_⟩
      dsimp only
      rw [r,show 2*n+n-2*n=n by ring]
      exact ⟨mul_ne_zero (mul_ne_zero e e) e,by unfold val;linear_combination h⟩
    obtain ⟨a,b,hv,ha|hb⟩ := TotalSumGoodPlaces.finite hp n n
    · exact regular hp h hv ha
    refine regular hp (a:=b) (b:=a) h ?_ ?_
    · unfold cubic at *
      linear_combination hv
    rwa [show n-b-a=n-a-b by ring]
  have pp : Nat.Prime p := Fact.out
  have options : p=2 ∨ p=5 ∨ p=7 := by interval_cases p <;> tauto
  rcases options with rfl|rfl|rfl
  · exact small.1 _
  · exact small.2.1 _
  exact small.2.2 _

#print axioms ready
end ThreeCubesResearch.Unscaled
