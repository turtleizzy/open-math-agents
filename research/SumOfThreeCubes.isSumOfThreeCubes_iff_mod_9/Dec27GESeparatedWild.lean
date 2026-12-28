import Dec27GESeparatedGood

/-! Local lifting of the separated norm at two and three. -/

namespace ThreeCubesResearch.Dec27GE.Separated
open Polynomial PairSumFibers

private theorem odd_cube (m : ℤ) (h : ¬(2:ℤ) ∣ m) : ∃ t : ℤ_[2], t^3=m := by
  have hm : (m:ZMod 2)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff m 1 2).mpr
      (show m ≡ 1 [ZMOD 2] by unfold Int.ModEq; omega)
  obtain ⟨t,ht⟩ := power_lift 1 m 3 (1:ZMod 2)
    (by simp [hm]) (by decide) (by decide) one_ne_zero
  exact ⟨t,by simpa using ht⟩

private theorem eight (m : ℤ) : Near 2 (8*m) := by
  by_cases h : (2:ℤ) ∣ m
  · have hm := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mpr h
    let G : ℤ[X] := X^3+36*X^2-30*X+7-C m
    have e : G.eval 1=14-m := by simp [G]
    have de : G.derivative.eval 1=45 := by
      simp [G,derivative_mul,derivative_pow]
    obtain ⟨t,ht,_⟩ := hensel_simple (p:=2) G 1
      (by rw [e,Int.cast_sub,hm];decide)
      (by rw [de];decide)
    have ht' : t^3+36*t^2-30*t+7-m=0 := by simpa [G,map_ofNat] using ht
    refine ⟨2*t,1,1,1,?_⟩
    rw [small]
    push_cast
    linear_combination 8*ht'
  obtain ⟨t,ht⟩ := odd_cube m h
  refine ⟨2*t,0,0,0,?_⟩
  unfold F
  push_cast
  linear_combination 8*ht

theorem near_two {m : ℤ} (h : m % 8 ≠ 4) : Near 2 m := by
  by_cases h4 : 4 ∣ m
  · obtain ⟨w,rfl⟩ := (show (8:ℤ) ∣ m by omega)
    exact eight w
  by_cases h2 : 2 ∣ m
  · obtain ⟨k,hk⟩ := h2
    obtain ⟨t,ht⟩ := odd_cube k (by omega)
    refine ⟨0,t,1,0,?_⟩
    rw [hk]
    unfold F
    push_cast
    linear_combination 2*ht
  obtain ⟨t,ht⟩ := odd_cube m h2
  exact ⟨t,0,0,0,by simp [F,ht]⟩

theorem cube_three {m c : ℤ} (hc : ¬3∣c) (eq : 9 ∣ m-c) :
    ∃ t : ℤ_[3], (c:ℤ_[3])*t^3=m := by
  obtain ⟨w,hw⟩ := eq
  have cu : (c:ZMod 3)≠0 := fun e => hc ((ZMod.intCast_zmod_eq_zero_iff_dvd c 3).mp e)
  let a : ZMod 3 := w/c
  have ax : (c:ZMod 3)*a=w := by dsimp [a];field_simp
  let G : ℤ[X] := C c*(X+3*X^2+3*X^3)-C w
  have e : G.eval (a.val:ℤ)=c*(a.val+3*(a.val:ℤ)^2+3*(a.val:ℤ)^3)-w := by simp [G]
  have de : G.derivative.eval (a.val:ℤ)=c*(1+6*(a.val:ℤ)+9*(a.val:ℤ)^2) := by
    simp [G,derivative_mul,derivative_pow]
    left
    ring
  obtain ⟨t,ht,_⟩ := hensel_simple (p:=3) G a.val
    (by rw [e]; push_cast;rw [ZMod.natCast_zmod_val];simp [show (3:ZMod 3)=0 by decide,ax])
    (by rw [de];push_cast;simp [show (6:ZMod 3)=0 by decide,show (9:ZMod 3)=0 by decide,cu])
  have ht' : (c:ℤ_[3])*(t+3*t^2+3*t^3)-w=0 := by simpa [G,map_ofNat] using ht
  have h : (m:ℤ_[3])-c=9*w := by exact_mod_cast hw
  exact ⟨1+3*t,by linear_combination 9*ht'-h⟩

private theorem seed_three (m : ℤ) (h : ¬3∣m) :
    ∃ S d : ℤ, 9 ∣ m-F S d 1 1 := by
  have cases : 9 ∣ m-1 ∨ 9 ∣ m-(-1) ∨ 9 ∣ m-56 ∨ 9 ∣ m-(-56) ∨
      9 ∣ m-247 ∨ 9 ∣ m-(-247) := by omega
  rcases cases with e|e|e|e|e|e
  · exact ⟨1,0,by rwa [show F (1:ℤ) 0 1 1 = 1 by decide]⟩
  · exact ⟨-1,0,by rwa [show F (-1:ℤ) 0 1 1 = -1 by decide]⟩
  · exact ⟨0,1,by rwa [show F (0:ℤ) 1 1 1 = 56 by decide]⟩
  · exact ⟨0,-1,by rwa [show F (0:ℤ) (-1) 1 1 = -56 by decide]⟩
  · exact ⟨-1,1,by rwa [show F (-1:ℤ) 1 1 1 = 247 by decide]⟩
  · exact ⟨1,-1,by rwa [show F (1:ℤ) (-1) 1 1 = -247 by decide]⟩

theorem near_three {m : ℤ} (h : ¬3∣m) : Near 3 m := by
  obtain ⟨S,d,hd⟩ := seed_three m h
  obtain ⟨t,ht⟩ := cube_three (by omega) hd
  refine ⟨t*S,t*d,1,1,?_⟩
  rw [homogeneous,mul_comm]
  unfold F at *
  push_cast at ht
  simpa using ht

#print axioms near_two
#print axioms near_three

end ThreeCubesResearch.Dec27GE.Separated
