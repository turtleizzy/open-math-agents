import Dec27TurnLift

/-! For the small primes away from three we use a zero second target modulo p. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open ResidualPadic

variable {p : ℕ} [Fact p.Prime] {A B c : ℤ}

theorem Coupled.scale (h : Coupled p A B 1) (hc : IsUnit (c:ℤ_[p])) :
    Coupled p A B c := by
  obtain ⟨w,f,g,q,hw,hq,h1,h2,h3⟩ := h
  obtain ⟨v,hv⟩ := hc.dvd (a:=q)
  rw [Int.cast_one,one_mul,hv] at h3
  exact ⟨w,f,g,v,hw,isUnit_of_mul_isUnit_right (hv ▸ hq),h1,h2,h3⟩

def AwaySeven (A : ℤ) := (A:ZMod 7)≠3 ∧ (A:ZMod 7)≠ -3

private theorem seven : ∀ a : ZMod 7, a≠3 → a≠ -3 →
    ∃ w f : ZMod 7, w≠0 ∧ w^3+f^3=a := by decide

theorem small_first (hp : p≠3) (h : p=7 → AwaySeven A) :
    ∃ w f : ZMod p, w≠0 ∧ w^3+f^3=A := by
  by_cases ha : (A:ZMod p)=0
  · exact ⟨1,-1,one_ne_zero,by rw [ha];ring⟩
  by_cases big : 11≤p
  · obtain ⟨w,f,e,_⟩ := regular (m:=1) big (by simp) ha
    rw [Int.cast_one,one_mul] at e
    by_cases hw : w=0
    · have hf : f≠0 := fun z => ha (by simpa [hw,z] using e.symm)
      exact ⟨f,w,hf,by rw [add_comm,e]⟩
    · exact ⟨w,f,hw,e⟩
  have prime : p.Prime := Fact.out
  have hm : p%3=2 ∨ p=7 := by
    have := prime.two_le
    interval_cases p <;> first | omega | (revert prime; decide)
  rcases hm with hm|rfl
  · obtain ⟨w,hw⟩ := (InertPrimeCancellation.cube_bijective hm).surjective (A:ZMod p)
    change w^3=A at hw
    exact ⟨w,0,fun e => ha (by simpa [e] using hw.symm),by simpa using hw⟩
  · exact seven _ (h rfl).1 (h rfl).2

theorem coupled_tame (hp : p≠3) (hb : p≤3000012 → (B:ZMod p)=0)
    (h : p=7 → AwaySeven A) (hc : c=1 ∨ c=3) : Coupled p A B c := by
  have e : Coupled p A B 1 := by
    by_cases big : 3000012<p
    · exact coupled_large big _ _
    obtain ⟨w,f,hw,he⟩ := small_first hp h
    exact coupled_lift hp ⟨w,f,-w,hw,neg_ne_zero.mpr hw,he,by rw [hb (by omega)];ring⟩
  rcases hc with rfl|rfl
  · exact e
  · apply e.scale
    apply unit_of_res
    rw [map_intCast]
    simpa using prime_ne_zero (p:=p) (q:=3) (by decide) hp

#print axioms coupled_tame
end ThreeCubesResearch.ReciprocalPlane.Turn
