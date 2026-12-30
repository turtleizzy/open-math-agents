import Dec30SCritVolume

/-! A single lower bound on the first gradient minimum controls both gaps. -/
namespace ThreeCubesResearch.SCrit
open Stride FX.Mesh

variable {q g K : ℤ} {u P : Vec}

theorem Gap.second (hq : 0 < q) (hg : 0 < g) (f : Gap (Tan P q) u g) :
    ∃ d : ℤ, g ≤ d ∧ d^2*sz u^3 ≤ q ∧
      ∃ v, Tan P q v ∧ cross u v ≠ 0 ∧ sz v ≤ 2*d*sz u := by
  classical
  have ex : ∃ m : ℕ, ¬ Gap (Tan P q) u (m:ℤ) := by
    refine ⟨(q+1).toNat,?_⟩
    rw [Int.toNat_of_nonneg (by omega)]
    intro e
    have t := e.tan_volume hq (by omega)
    have l := one_le_pow₀ (show 1 ≤ sz u by have := sz_pos f.ne; omega) (n:=3)
    nlinarith [mul_le_mul_of_nonneg_left l (sq_nonneg (q+1))]
  let m := Nat.find ex
  have k : ¬ Gap (Tan P q) u (m:ℤ) := Nat.find_spec ex
  have big : g < (m:ℤ) := lt_of_not_ge fun h => k (f.mono h)
  have z : Gap (Tan P q) u ((m:ℤ)-1) := by
    have t := not_not.mp (Nat.find_min ex (m:=m-1) (by change m-1 < m; omega))
    rwa [Nat.cast_sub (by omega),Nat.cast_one] at t
  obtain a|⟨v,y,c,p⟩ := f.toFirst.alternative (m:ℤ)
  · exact (k a).elim
  exact ⟨m-1,by omega,z.tan_volume hq (by omega),v,y,c,p.le.trans
    (mul_le_mul_of_nonneg_right (by omega) (sz_nonneg _))⟩

theorem Gap.cross_small (hq : 0 < q) (hg : 0 < g) (unit : UnitAt P q)
    (f : Gap (Tan P q) u g) : ∃ x, Ray P q x ∧ x ≠ 0 ∧ g*sz x^3 ≤ 64*q^2 := by
  obtain ⟨d,gd,t,v,y,c,p⟩ := f.second hq hg
  have pu := sz_pos f.ne
  have pd := hg.trans_le gd
  refine ⟨cross u v,f.mem.cross_mem y unit,c,?_⟩
  have b := (cross_sz u v).trans (mul_le_mul_of_nonneg_left p (by positivity))
  calc
    _ ≤ d*(2*sz u*(2*d*sz u))^3 := mul_le_mul gd
      (pow_le_pow_left₀ (sz_nonneg _) b 3) (pow_nonneg (sz_nonneg _) _) pd.le
    _ = 64*(d^2*sz u^3)^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) t 2) (by decide)

theorem no_gap (hq : 0 < q) (unit : UnitAt P q) (hk : 0 < K) (hg : 64*K < g)
    (lower : ∀ x, Ray P q x → x ≠ 0 → q^2 ≤ K*sz x^3) :
    ¬ Large P q g := by
  have pg : 0 < g := by omega
  rintro (⟨u,f⟩|⟨u,f⟩)
  · have p := sz_pos f.ne
    have k := (lower _ f.mem f.ne).trans (le_rfl)
    have t := f.ray_volume hq pg unit
    have l := le_of_mul_le_mul_right (t.trans k) (by positivity : 0 < sz u^3)
    nlinarith
  obtain ⟨v,e,n,t⟩ := f.cross_small hq pg unit
  have k := mul_le_mul_of_nonneg_left (lower _ e n) (show (0:ℤ) ≤ 64 by decide)
  have l := le_of_mul_le_mul_right (show g*sz v^3 ≤ 64*K*sz v^3 by linarith)
    (by have := sz_pos n; positivity : 0 < sz v^3)
  exact hg.not_ge l

#print axioms Gap.second
#print axioms Gap.cross_small
#print axioms no_gap

end ThreeCubesResearch.SCrit
