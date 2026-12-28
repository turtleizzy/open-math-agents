import Dec27IDRadialStep

/-! Exact stability after the first tangent at a noncube prime inert in Q(√3). -/
namespace ThreeCubesResearch.ID.Radial
open CubicPath

variable {p : ℕ} [Fact p.Prime] {n k m l : ℤ} {A B C : Point ℤ}

theorem unit_D (hs : ¬ ∃ t : ZMod p, (3:ZMod p)=t^2)
    (hc : IsCoprime m l) : ¬ (p:ℤ)∣D m l := by
  intro h
  have eq := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mpr h
  unfold D at eq
  push_cast at eq
  have e : (2*(m:ZMod p)+l)^2=3*(l:ZMod p)^2 := by linear_combination 2*eq
  by_cases h0 : (l:ZMod p)=0
  · have h1 : (2:ZMod p)≠0 := fun hh => hs ⟨1,by linear_combination hh⟩
    have h2 : (m:ZMod p)=0 := by
      have hz : 2*(m:ZMod p)=0 := eq_zero_of_pow_eq_zero (by simpa [h0] using e :
        (2*(m:ZMod p))^2=0)
      exact (mul_eq_zero.mp hz).resolve_left h1
    obtain ⟨a,b,hc⟩ := hc
    have t := congrArg (fun k : ℤ => (k:ZMod p)) hc
    push_cast at t
    simp [h2,h0] at t
  · exact hs ⟨(2*m+l)/(l:ZMod p),by rw [div_pow,e,mul_div_cancel_right₀ _ (pow_ne_zero 2 h0)]⟩

theorem prim_step (ha : On n A) (hb : On n B) (ht : mix n A B=0)
    (hr : Rate n m l A B) (hk : k≠0) (hs : step A B m l=scale k C) :
    On n C ∧ mix n B C=0 ∧ (D m l)^2*mix n C B=n*gap m l*C 3^2*B 3 := by
  have on := step_on ha hb ht hr
  have ta := step_tangent hb hr
  have ra := step_rate hb ht hr
  rw [hs] at on ta ra
  have hd : D m l*A 3*B 3=k*C 3 := congrFun hs 3
  unfold On scale at on
  unfold mix scale at ta ra
  refine ⟨?_,?_,?_⟩
  · unfold On
    apply mul_left_cancel₀ (pow_ne_zero 3 hk)
    linear_combination on
  · unfold mix
    apply mul_left_cancel₀ hk
    linear_combination ta
  · unfold mix
    apply mul_left_cancel₀ (pow_ne_zero 2 hk)
    linear_combination (D m l)^2*ra+
      n*gap m l*B 3*(D m l*A 3*B 3+k*C 3)*hd

theorem stable (ha : On n A) (hb : On n B) (ht : mix n A B=0)
    (hr : Rate n m l A B) (hc : IsCoprime m l)
    (hk : k≠0) (hs : step A B m l=scale k C)
    (hn : ¬ ∃ t : ZMod p, (n:ZMod p)=t^3) (hd : ¬ ∃ t : ZMod p, (3:ZMod p)=t^2)
    (hp : Primitive p B) (hp' : Primitive p C) (r : ℕ) :
    (p:ℤ)^r ∣ B 3 ↔ (p:ℤ)^r ∣ C 3 := by
  have hl : ¬ (p:ℤ)∣D m l^2 := by
    have pr : Prime (p:ℤ) := Nat.prime_iff_prime_int.mp Fact.out
    exact fun h => unit_D hd hc (pr.dvd_of_dvd_pow h)
  obtain ⟨hc',ht',hr'⟩ := prim_step ha hb ht hr hk hs
  exact same_power hn hl hb hc' hp hp'
    (by simp [Mixed,ht']) ⟨n*gap m l,by rw [hr'];ring⟩ r

#print axioms unit_D
#print axioms prim_step
#print axioms stable

end ThreeCubesResearch.ID.Radial
