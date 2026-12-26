import Dec26TriPlain

/-! Each primitive norm satisfying the root condition works as the
desired pair sum. A rotation by one of the six units handles three. -/
namespace ThreeCubesResearch.TriLift
open NormGrid EisensteinResidual QuadraticAlgebra NormLift

private def hits (a b r : ZMod 9) : Prop :=
  a-2*b=r ∨ -(a-2*b)=r ∨ a+b=r ∨ -(a+b)=r ∨ b-2*a=r ∨ -(b-2*a)=r
deriving Decidable

set_option maxHeartbeats 2000000 in
private theorem six : ∀ a b : ZMod 9, let p := a^2-a*b+b^2
    3*p=3 → hits a b (p*p) ∧ hits a b (7*(p*p)) := by decide +kernel

private theorem realize (C : Eis) (r : ℤ) (h : hits C.re C.im r) :
    ∃ T : Eis, T.norm=1 ∧ ell (T*star C) ≡ r [ZMOD 9] := by
  obtain ⟨a,b⟩ := C
  change hits (a:ZMod 9) (b:ZMod 9) (r:ZMod 9) at h
  rcases h with h|h|h|h|h|h
  · refine ⟨pair 1 0,by decide,?_⟩
    rw [show ell (pair 1 0*star (⟨a,b⟩:Eis))= a-2*b by simp [pair,ell];ring]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)
  · refine ⟨pair (-1) 0,by decide,?_⟩
    rw [show ell (pair (-1) 0*star (⟨a,b⟩:Eis))= -(a-2*b) by simp [pair,ell];ring]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)
  · refine ⟨pair 0 1,by decide,?_⟩
    rw [show ell (pair 0 1*star (⟨a,b⟩:Eis))= a+b by simp [pair,ell];ring]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)
  · refine ⟨pair 0 (-1),by decide,?_⟩
    rw [show ell (pair 0 (-1)*star (⟨a,b⟩:Eis))= -(a+b) by simp [pair,ell]]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)
  · refine ⟨pair (-1) (-1),by decide,?_⟩
    rw [show ell (pair (-1) (-1)*star (⟨a,b⟩:Eis))= b-2*a by simp [pair,ell];ring]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)
  · refine ⟨pair 1 1,by decide,?_⟩
    rw [show ell (pair 1 1*star (⟨a,b⟩:Eis))= -(b-2*a) by simp [pair,ell];ring]
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (by push_cast; exact h)

theorem rotation {C : Eis} {n : ℤ} (hu : IsCoprime 3 C.norm) (h : Allowed n) :
    ∃ T : Eis, T.norm=1 ∧ Base n (ell (T * star C)) (C.norm*C.norm) := by
  have eh : C.norm ≡ 1 [ZMOD 3] := (ZMod.intCast_eq_intCast_iff _ _ _).mp (by
    rw [mod_three hu,Int.cast_one])
  have eq : 3*C.norm ≡ 3 [ZMOD 9] := by
    obtain ⟨q,hq⟩ := eh.dvd
    refine Int.modEq_iff_dvd.mpr ⟨q,by linear_combination 3*hq⟩
  have ep : 3*(C.norm:ZMod 9)=3 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr eq
  have both : hits C.re C.im ((C.norm*C.norm:ℤ):ZMod 9) ∧
      hits C.re C.im ((7*(C.norm*C.norm):ℤ):ZMod 9) := by
    rw [norm_formula] at ep ⊢
    push_cast at ep ⊢
    exact six _ _ ep
  have cast {x y : ℤ} (h1 : x ≡ y [ZMOD 9]) (h2 : y ≡ 1 [ZMOD 3]) :
      (x:ZMod 3)=1 := by
    simpa using (ZMod.intCast_eq_intCast_iff _ _ _).mpr
      ((h1.of_dvd (by decide : (3:ℤ) ∣ 9)).trans h2)
  have h2 : C.norm*C.norm ≡ 1 [ZMOD 3] := by simpa using eh.mul eh
  rcases h with h|h
  · obtain ⟨T,hT,hv⟩ := realize _ _ both.1
    exact ⟨T,hT,cast hv h2,Or.inl ⟨h,hv.symm.dvd⟩⟩
  · obtain ⟨T,hT,hv⟩ := realize _ _ both.2
    refine ⟨T,hT,cast hv ?_,Or.inr ⟨h,?_⟩⟩
    · simpa using (show (7:ℤ) ≡ 1 [ZMOD 3] by decide).mul h2
    obtain ⟨v,hv⟩ := hv.dvd
    refine ⟨3*(C.norm*C.norm)-4*v,?_⟩
    linear_combination -4*hv

theorem at_factor {n : ℤ} {C : Eis} (hn : n≠0) (ha : Allowed n) (hf : Factor n C)
    (k : ℕ) : Output n C.norm (3^k) := by
  obtain ⟨T,hT,hb⟩ := rotation hf.unit ha
  exact project hn hf.prim hf.cop hf.unit hf.root (by rw [hT,one_mul]) hb k

#print axioms at_factor
end ThreeCubesResearch.TriLift
