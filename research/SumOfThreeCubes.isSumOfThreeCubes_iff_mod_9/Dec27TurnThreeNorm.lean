import Dec27TurnLift

/-! The ramified prime. The extra factor of three in the norm is exact. -/
namespace ThreeCubesResearch.ReciprocalPlane.Turn
open PairSumFibers

variable {n A B c : ℤ}

def Sign9 (x : ZMod 9) : Prop := x=1 ∨ x= -1

def Allow9 (x : ZMod 9) : Prop := Sign9 x ∨ x=2 ∨ x= -2

def AtThree (A c : ℤ) : Prop :=
  (c=3 ∧ (A:ZMod 9)=0) ∨ (c=1 ∧ Allow9 A)

private theorem ternary (h : (n:ZMod 9)=1 ∨ (n:ZMod 9)= -1) :
    ∃ u : ℤ_[3], u^3=n := by
  rcases h with h|h
  · have eq : n≡1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (1+3*k) (by omega) ⟨k^2*(1+k),by linear_combination -hk⟩
  · have eq : n≡-1 [ZMOD 9] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by simpa using h)
    obtain ⟨k,hk⟩ := eq.symm.dvd
    exact three_lift n (-1+3*k) (by omega) ⟨k^2*(-1+k),by linear_combination -hk⟩

private theorem sign_unit (h : Sign9 n) : ∃ w : ℤ_[3], IsUnit w ∧ w^3=n := by
  obtain ⟨w,hw⟩ := ternary h
  refine ⟨w,unit_of_res ?_,hw⟩
  have hr := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) hw
  rw [map_pow,map_intCast,ZMod.pow_card] at hr
  rw [hr]
  let ρ := ZMod.castHom (by decide : 3∣9) (ZMod 3)
  rcases h with h|h
  · have e := congrArg ρ h
    rw [map_intCast,map_one] at e
    rw [e]
    exact one_ne_zero
  · have e := congrArg ρ h
    rw [map_intCast,map_neg,map_one] at e
    rw [e]
    exact neg_ne_zero.mpr one_ne_zero

private theorem seed (h : AtThree A c) : ∃ f : ℤ, Sign9 ((A:ZMod 9)-f^3) := by
  rcases h with ⟨_,e⟩|⟨_,e|e|e⟩
  · exact ⟨1,Or.inr (by rw [e];norm_num)⟩
  · exact ⟨0,by simpa using e⟩
  · exact ⟨1,Or.inl (by rw [e];norm_num)⟩
  · exact ⟨-1,Or.inr (by rw [e];norm_num)⟩

theorem factor_three {w f g : ℤ_[3]} (hw : IsUnit w) (e : w^3+f^3=A) (eg : w^3+g^3=B)
    (ha : AtThree A c) (hb : (B:ZMod 9)=0) :
    ∃ q : ℤ_[3], IsUnit q ∧ f^2+f*g+g^2=c*q := by
  let ρ := ZMod.castHom (by decide : 3∣9) (ZMod 3)
  have hb3 := congrArg ρ hb
  rw [map_intCast,map_zero] at hb3
  have h1 := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) e
  have h2 := congrArg (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) eg
  rw [map_add,map_pow,map_pow,map_intCast,ZMod.pow_card,ZMod.pow_card] at h1 h2
  rw [hb3] at h2
  rcases ha with ⟨rfl,h0⟩|⟨rfl,ha⟩
  · have h3 := congrArg ρ h0
    rw [map_intCast,map_zero] at h3
    rw [h3] at h1
    have hd : g-f ∈ RingHom.ker (PadicInt.toZMod : ℤ_[3] →+* ZMod 3) := by
      rw [RingHom.mem_ker,map_sub]
      linear_combination h2-h1
    rw [PadicInt.ker_toZMod,PadicInt.maximalIdeal_eq_span_p,Ideal.mem_span_singleton] at hd
    obtain ⟨b,hb⟩ := hd
    norm_num at hb
    have hf : PadicInt.toZMod f≠0 := by
      intro he
      rw [he,add_zero] at h1
      exact (hw.map PadicInt.toZMod).ne_zero h1
    refine ⟨f^2+3*f*b+3*b^2,unit_of_res ?_,?_⟩
    · rw [map_add,map_add,map_pow,map_mul,map_mul,map_mul,map_ofNat,
        show (3:ZMod 3)=0 by decide]
      simpa using pow_ne_zero 2 hf
    · rw [show g=3*b+f by linear_combination hb]
      push_cast
      ring
  · have hn : (A:ZMod 3)≠0 := by
      rcases ha with (e|e)|e|e <;>
        have eq := congrArg ρ e <;> simp only [map_intCast,map_neg,map_one,map_ofNat] at eq <;>
        rw [eq] <;> decide
    refine ⟨f^2+f*g+g^2,unit_of_res ?_,by rw [Int.cast_one,one_mul]⟩
    intro h
    rw [map_add,map_add,map_mul,map_pow,map_pow] at h
    apply hn
    rw [←h1,←h2]
    exact congrArg (PadicInt.toZMod w + ·)
      ((by decide : ∀ a b : ZMod 3, a^2+a*b+b^2=0 → a=b) _ _ h)

theorem coupled_three (ha : AtThree A c) (hb : (B:ZMod 9)=0) : Coupled 3 A B c := by
  obtain ⟨f,hf⟩ := seed ha
  obtain ⟨w,hw,ew⟩ := sign_unit (n:=A-f^3) (by simpa using hf)
  have hg : Sign9 ((B-A+f^3:ℤ):ZMod 9) := by
    push_cast
    rw [hb]
    rcases hf with hf|hf
    · exact Or.inr (by linear_combination -hf)
    · exact Or.inl (by linear_combination -hf)
  obtain ⟨g,_,eg⟩ := sign_unit hg
  push_cast at ew eg
  have h1 : w^3+(f:ℤ_[3])^3=A := by linear_combination ew
  have h2 : w^3+g^3=B := by linear_combination ew+eg
  obtain ⟨q,hq,e⟩ := factor_three hw h1 h2 ha hb
  exact ⟨w,f,g,q,hw,hq,h1,h2,e⟩

#print axioms factor_three
#print axioms coupled_three
end ThreeCubesResearch.ReciprocalPlane.Turn
