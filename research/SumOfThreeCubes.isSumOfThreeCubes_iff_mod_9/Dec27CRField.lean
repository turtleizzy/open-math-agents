import Dec27CRFieldScalar
import Dec27TransferBasic
import Dec27CRFull
import Dec26Detect

/-! The split-prime step of the residual transfer. Both components can
be prescribed with the same two binary cubic factors. -/

namespace ThreeCubesResearch.CRSplit.Full
open EisensteinResidual ResidualTransfer CubicJacobi

section Split
variable {p : ℕ} [Fact p.Prime]

private theorem reductions (sp : p%3=1) :
    ∃ α β : Eis →+* ZMod p, α root ≠ β root := by
  obtain ⟨u,ho⟩ := exists_prime_orderOf_dvd_card (G:=(ZMod p)ˣ) 3
    (by rw [Fintype.card_units,ZMod.card];omega)
  have h3 : u^3=1 := by rw [←ho];exact pow_orderOf_eq_one _
  have ne : (u:ZMod p)≠1 := by intro h;have h1 : u=1 := Units.ext h;simp [h1] at ho
  have he : (u:ZMod p)^3=1 := congrArg (fun q : (ZMod p)ˣ => (q:ZMod p)) h3
  have h3' : ((u:ZMod p)^2)^3=1 := by rw [←pow_mul,mul_comm,pow_mul,he,one_pow]
  have ne' : (u:ZMod p)^2≠1 := by
    intro e
    rw [pow_succ,e,one_mul] at he
    exact ne he
  obtain ⟨α,hα⟩ := CubicPatch.lift_root he ne
  obtain ⟨β,hβ⟩ := CubicPatch.lift_root h3' ne'
  exact ⟨α,β,by rw [hα,hβ];exact CubicPatch.conjugate_distinct he ne⟩

private theorem components {α β : Eis →+* ZMod p} (hne : α root ≠ β root)
    (r s : ZMod p) : ∃ A : Eis, α A=r ∧ β A=s := by
  let y := (r-s)/(α root-β root)
  have h : y*(α root-β root)=r-s := div_mul_cancel₀ _ (sub_ne_zero.mpr hne)
  let x := s-y*β root
  let A : Eis := ⟨x.val,y.val⟩
  have hr : (A.re:ZMod p)=x := by simp [A]
  have hi : (A.im:ZMod p)=y := by simp [A]
  refine ⟨A,?_⟩
  rw [InertSymbol.image α,InertSymbol.image β,hr,hi]
  unfold x
  exact ⟨by linear_combination h,by ring⟩

private theorem compare {α β : Eis →+* ZMod p} (hne : α root ≠ β root)
    {A B : Eis} (ha : α A=α B) (hb : β A=β B) : Rel p A B := by
  rw [InertSymbol.image α A,InertSymbol.image α B] at ha
  rw [InertSymbol.image β A,InertSymbol.image β B] at hb
  have hi : (A.im:ZMod p)=(B.im:ZMod p) := by
    apply mul_right_cancel₀ (sub_ne_zero.mpr hne)
    linear_combination ha-hb
  have hr : (A.re:ZMod p)=(B.re:ZMod p) := by rw [hi] at ha;exact add_right_cancel ha
  exact ⟨(ZMod.intCast_eq_intCast_iff _ _ _).mp hr,(ZMod.intCast_eq_intCast_iff _ _ _).mp hi⟩

theorem split_product (sp : p%3=1) {b : ℤ} (nb : ¬(p:ℤ)∣b) (Q : Eis) :
    ∃ A B C E : Eis, Rel p (D b A B * D b C E) Q := by
  have na : (b:ZMod p)≠0 := mt (ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp nb
  obtain ⟨α,β,hne⟩ := reductions sp
  obtain ⟨a,v,c,e,h⟩ := scalar_product sp na (α Q)
  obtain ⟨a',v',c',e',h'⟩ := scalar_product sp na (β Q)
  obtain ⟨A,ha,ha'⟩ := components hne a a'
  obtain ⟨B,hb,hb'⟩ := components hne v v'
  obtain ⟨C,hc,hc'⟩ := components hne c c'
  obtain ⟨E,he,he'⟩ := components hne e e'
  refine ⟨A,B,C,E,compare hne ?_ ?_⟩
  · simpa only [D,map_mul,map_sub,map_pow,map_intCast,ha,hb,hc,he] using h
  · simpa only [D,map_mul,map_sub,map_pow,map_intCast,ha',hb',hc',he'] using h'

end Split

private theorem seven_sum : ∀ u : ZMod 7, u≠0 → u≠3 → u≠4 →
    ∃ x z : ZMod 7, x^3+z^3=u := by decide +kernel

theorem local_split {p : ℕ} (hp : p.Prime) (sp : p%3=1) {b Y : ℤ}
    (hu : ¬(p:ℤ)∣Y^3-b) (hy : ((p:ℤ)∣b → Y ≡ 1 [ZMOD p])) (h7 : GoodSeven b Y) :
    ∃ A B C E : Eis, f (D b A B * D b C E) ≡ Y^3-b [ZMOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hd : (p:ℤ)∣b
  · refine ⟨1,0,1,0,?_⟩
    have hb : b ≡ 0 [ZMOD p] := Int.modEq_zero_iff_dvd.mpr hd
    have e : f (D b 1 0 * D b 1 0)=1 := by
      simp [D]
      change (1:ℤ)^3+0^3=1
      decide
    rw [e]
    simpa using ((hy hd).pow 3).sub hb |>.symm
  have sol : ∃ x z : ZMod p, x^3+z^3=((Y^3-b:ℤ):ZMod p) := by
    by_cases eq : p=7
    · subst p
      refine seven_sum _ (mt (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hu) ?_ ?_
      · have h : ¬Y^3-b ≡ 3 [ZMOD ((7:ℕ):ℤ)] := h7.2.1
        rw [←ZMod.intCast_eq_intCast_iff] at h
        simpa only [Int.cast_ofNat] using h
      · have h : ¬Y^3-b ≡ 4 [ZMOD ((7:ℕ):ℤ)] := h7.2.2
        rw [←ZMod.intCast_eq_intCast_iff] at h
        simpa only [Int.cast_ofNat] using h
    exact MAHall.two_cubes eq _
  obtain ⟨x,z,hxz⟩ := sol
  let Q : Eis := ⟨x.val,z.val⟩
  obtain ⟨A,B,C,E,hQ⟩ := split_product sp hd Q
  refine ⟨A,B,C,E,hQ.f.trans ((ZMod.intCast_eq_intCast_iff _ _ _).mp ?_)⟩
  simpa [f,Q] using hxz

#print axioms split_product
#print axioms local_split

end ThreeCubesResearch.CRSplit.Full
