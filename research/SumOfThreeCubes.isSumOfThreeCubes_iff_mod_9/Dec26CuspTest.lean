import Dec26CuspMark

/-! An integer norm test, including every signed level and a nonsquare
discriminant with an arbitrarily large prime factor. -/
namespace ThreeCubesResearch.CuspIndex
open SumOfThreeCubes

def disc (c k u : ℤ) : ℤ := u^3*(u+4*c*k)

def entry (s F c k u : ℤ) : ℤ :=
  24*s*k^3*F+u^2+2*u*c*k-2*c^2*k^2

def Test (n : ℤ) (N : ℕ) : Prop :=
  ∃ s F G c q k u : ℤ,
    s≠0 ∧ F≠0 ∧ G≠0 ∧ k≠0 ∧ F*G=s^3-4*n ∧
    G ∣ 4*F^2 ∧ G ∣ 4*q^2 ∧ c^2=12*s*q ∧
    ¬ IsSquare (disc c k u) ∧
    (∃ p : ℕ, N<p ∧ p.Prime ∧ (p:ℤ) ∣ u ∧ ¬(p:ℤ)^2 ∣ u) ∧
    entry s F c k u ^ 2 - disc c k u = -144*s^2*k^3*G ∧
    ∃ x : ℤ, F*u+c*(F*k-q)= -3*s*(2*x-s)

variable {n s F G c q k u x : ℤ}

theorem norm_iff (hs : s≠0) (hk : k≠0) (e : c^2=12*s*q) :
    entry s F c k u ^ 2 - disc c k u = -144*s^2*k^3*G ↔
    F*u^2+2*c*(F*k-q)*u+12*s*k*(F*k-q)^2= -3*s*G := by
  have h : entry s F c k u ^ 2 - disc c k u =
      48*s*k^3*(F*u^2+2*c*(F*k-q)*u+12*s*k*(F*k-q)^2) := by
    unfold entry disc
    linear_combination (4*c^2*k^4-8*c*k^3*u-96*s*k^5*F+48*s*k^4*q)*e
  rw [h,show -144*s^2*k^3*G=48*s*k^3*(-3*s*G) by ring]
  exact ⟨fun h' => mul_left_cancel₀ (show 48*s*k^3≠0 by positivity) h',
    fun h' => congrArg (fun t => 48*s*k^3*t) h'⟩

theorem solve (hs : s≠0) (hk : k≠0) (ef : F*G=s^3-4*n) (e : c^2=12*s*q)
    (h : entry s F c k u ^ 2-disc c k u = -144*s^2*k^3*G)
    (hx : F*u+c*(F*k-q)= -3*s*(2*x-s)) : n=x^3+(s-x)^3+(F*k-q)^3 := by
  have hp : Pair s F G (F*k-q) (2*x-s) c k u :=
    ⟨by simpa only [sub_sub_cancel] using e,hx,(norm_iff hs hk e).mp h⟩
  have hr := recover_level hs ef hp
  apply mul_left_cancel₀ (by decide : (4:ℤ)≠0)
  linear_combination -hr

private theorem choose (h : IsSumOfThreeCubes n) :
    ∃ x y z : ℤ, n=x^3+y^3+z^3 ∧ x+y≠0 ∧ x≠y ∧ z≠0 ∧ (x+y)^3≠4*n := by
  obtain ⟨x,y,z,e,hs,hd,hz,_⟩ := Flex.ordered h
  by_cases ht : (x+y)^3=4*n
  · have hm : 2 ∣ x+y := Int.prime_two.dvd_of_dvd_pow (n:=3) ⟨2*n,by rw [ht]; ring⟩
    obtain ⟨v,hv⟩ := hm
    rw [hv] at ht
    have hn : n=2*v^3 := by linarith
    have hne : v≠0 := by omega
    refine ⟨v,0,v,by rw [hn];ring,by omega,hne,hne,?_⟩
    rw [add_zero,hn]
    exact fun he => (pow_ne_zero 3 hne) (by linarith)
  exact ⟨x,y,z,e,hs,hd,hz,ht⟩

theorem make (h : IsSumOfThreeCubes n) (N : ℕ) : Test n N := by
  obtain ⟨x,y,z,e,hs,hd,hz,ht⟩ := choose h
  have h1 : (x+y)^3+3*(x+y)*(x-y)^2+4*z^3=4*n := by linear_combination -4*e
  obtain ⟨F,G,a,b,d,ef,hg,hz',he⟩ := get_pair hs ht h1
  have hf : F≠0 ∧ G≠0 := mul_ne_zero_iff.mp (by rw [ef]; exact sub_ne_zero.mpr ht)
  obtain ⟨c,k,u,hp,hk,hns,hm⟩ := regular he hs hz (sub_ne_zero.mpr hd) hf.2 N
  refine ⟨x+y,F,G,c,F*k-z,k,u,hs,hf.1,hf.2,hk,ef,hg,square_sub hg hz' k,
    hp.1,hns,hm,(norm_iff hs hk hp.1).mpr ?_,x,?_⟩
  · rw [sub_sub_cancel]
    exact hp.2.2
  · rw [sub_sub_cancel,show 2*x-(x+y)=x-y by ring]
    exact hp.2.1

theorem test_iff (n : ℤ) (N : ℕ) : IsSumOfThreeCubes n ↔ Test n N := by
  refine ⟨fun h => make h N,?_⟩
  rintro ⟨s,F,G,c,q,k,u,hs,_,_,hk,ef,_,_,e,_,_,h,x,hx⟩
  exact ⟨x,s-x,F*k-q,solve hs hk ef e h hx⟩

theorem criterion (N : ℕ) :
    (∀ n : ℤ, IsSumOfThreeCubes n ↔ ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9])) ↔
    ∀ n : ℤ, ¬(n ≡ 4 [ZMOD 9] ∨ n ≡ 5 [ZMOD 9]) → Test n N := by
  constructor
  · exact fun h n ha => make ((h n).mpr ha) N
  · exact fun h n => ⟨mod_9_of_isSumOfThreeCubes n,
      fun ha => (test_iff n N).mpr (h n ha)⟩

#print axioms norm_iff
#print axioms solve
#print axioms make
#print axioms test_iff
#print axioms criterion

end ThreeCubesResearch.CuspIndex
