import Dec27RayFamily

/-! The exact cutoff can persist after imposing all the finite tests in the family. -/
namespace ThreeCubesResearch.RayConic
open GUCone.Approx

variable {p m : ℕ} {n z B s : ℤ}

theorem missing (hp : p.Prime) (h3 : p%3=2) (hg : 3 < p)
    (hz : z^3 ≡ n+2 [ZMOD (p:ℤ)]) (hs : s ≡ 1 [ZMOD (p:ℤ)]) :
    ¬∃ x : ℤ, x^3+(s-x)^3+z^3=n := by
  rintro ⟨x,hx⟩
  let : Fact p.Prime := ⟨hp⟩
  have hn : (3:ZMod p) ≠ 0 := by
    exact_mod_cast (show ((3:ℕ):ZMod p) ≠ 0 from
      fun e => Nat.not_dvd_of_pos_of_lt (by decide) hg ((CharP.cast_eq_zero_iff _ p _).mp e))
  have he := congrArg (Int.cast (R:=ZMod p)) hx
  have hz' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hz
  have hs' := (ZMod.intCast_eq_intCast_iff _ _ _).mpr hs
  push_cast at he hz' hs'
  rw [hz',hs'] at he
  have ht : (x:ZMod p)^2-x+1=0 := by
    apply mul_left_cancel₀ hn
    linear_combination he
  have hx' : (x:ZMod p) = -1 := by
    apply (InertPrimeCancellation.cube_bijective h3).injective
    change (x:ZMod p)^3=(-1:ZMod p)^3
    linear_combination ((x:ZMod p)+1)*ht
  rw [hx'] at ht
  exact hn (by linear_combination ht)

theorem cutoff (h : TestFamily n) (hm : 0 < m) (K : ℤ) {u v : ℝ}
    (hu : 1/4 ≤ u) (huv : u<v) (hv : v ≤ 1/3) :
    ∃ q z j : ℤ, K < q ∧
      u < ((z:ℝ)+q^2)/q^2 ∧ ((z:ℝ)+q^2)/q^2 < v ∧
      Band n (q^2) z q j ∧ Pass n m (q^2) z ∧
      Circle n (q^2) z q 0 2 ∧ Circle n (q^2) z q 0 (-2) ∧
      (∀ d t r : ℤ, 0 < d → d ≤ q → Circle n (q^2) z d t r →
        d=q ∧ t=0 ∧ (r=2 ∨ r= -2)) := by
  obtain ⟨p,hg,hp,h3⟩ := Nat.forall_exists_prime_gt_and_modEq
    (6*m) (a:=2) (q:=3) (by decide) (by decide)
  have hp3 : p%3=2 := by unfold Nat.ModEq at h3;omega
  have hI : Inert (p:ℤ) := ⟨by simpa using hp,by simpa using hp3⟩
  obtain ⟨B,hB⟩ := hI.cube (n+2)
  have hc := (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (by positivity) hg)).symm
  obtain ⟨_,_,_,_,_,_,_,f⟩ := h m p hm hp.pos hc
  obtain ⟨q,z,j,hq,_,_,hs,hz,lo,hi,b,ps,p1,p2⟩ := f B K u v hu huv hv
  have miss := missing hp hp3 (by omega) ((hz.pow 3).trans hB) hs
  refine ⟨q,z,j,hq,lo,hi,b,ps,p1,p2,?_⟩
  intro d t r hd hl he
  by_cases ht : t=0
  · subst t
    have hal := b.boundary he hd hl
    exact ⟨hal.1,rfl,hal.2⟩
  obtain ⟨_,x,hx,_⟩ := b.interior he hd hl ht
  exact (miss ⟨x,hx⟩).elim

#print axioms missing
#print axioms cutoff
end ThreeCubesResearch.RayConic
