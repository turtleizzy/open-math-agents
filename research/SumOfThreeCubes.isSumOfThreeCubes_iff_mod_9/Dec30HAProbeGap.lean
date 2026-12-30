import Dec30HAProbeSize

/-! Distinct affine readings cost an extra square-root factor at every modulus, even on a pure pole. -/
namespace ThreeCubesResearch.HA

open Finset Stride FX.Mesh DyadicCount QuadLift
open scoped Classical
set_option maxHeartbeats 1200000
noncomputable section

variable {n D C E : ℤ} {A : Vec} {T : ℕ → Vec} {a b c d q r g B i j k m : ℕ}

open Splice LC
variable {X Y U V R : Vec} {t : ℤ}

variable {x : Anchor n}

theorem Probe.separation (Z : Probe n x.D x.A) (s : Cut x.D q g B)
    (a : Hit n x.points q X) (b : Hit n x.points q Y) (e : Z.read X ≠ Z.read Y) :
    (B:ℤ)*q^2 ≤ Z.cap*(sz X + sz Y)^2 := by
  have hq : 0 < q := s.eq ▸ Nat.mul_pos s.gp s.bp
  obtain ⟨V,nv,f,r⟩ := hit_displacement hq a b (fun c => e (congrArg _ c))
  obtain ⟨t,_,d,k⟩ := x.classes s a
  have v := polar_transfer k.bad (show (B:ℤ) ∣ 3*polar V X by
    rw [←s.int_eq] at r;exact (dvd_mul_left _ _).trans r)
  have c := (s.bcop x.good.three).dvd_of_dvd_mul_left v
  have j : (B:ℤ) ∣ norm2 x.D (dot V Z.U,dot V Z.V) :=
    norm2_dvd ((Z.linear_part V d).dvd_iff.mp c) d
  have p : (dot V Z.U,dot V Z.V) ≠ 0 := by
    intro w
    apply e
    have l (T : Vec) (u : dot V T = 0) : dot X T = dot Y T := by
      have d := congrArg (fun W => dot W T) f
      simp only [dot,Pi.smul_apply,smul_eq_mul,Pi.sub_apply] at d u ⊢
      linear_combination d - (q:ℤ)*u
    unfold read
    rw [l _ (congrArg Prod.fst w),l _ (congrArg Prod.snd w)]
  have z := (Int.le_of_dvd (norm2_pos x.good p) j).trans (Z.diff_upper x.good V)
  have h : (q:ℤ)*sz V ≤ sz X+sz Y := by
    rw [← abs_of_nonneg (Nat.cast_nonneg q : 0 ≤ (q:ℤ)),←sc_sz,f,add_comm]
    exact sub_sz _ _
  have u := sz_pos nv
  exact (mul_le_mul_of_nonneg_right z (sq_nonneg (q:ℤ))).trans
    ((show Z.cap*sz V^2*(q:ℤ)^2 = Z.cap*((q:ℤ)*sz V)^2 by ring).le.trans
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h _) (Z.cap_pos x.good).le))

theorem Probe.equal (Z : Probe n x.D x.A) (s : Cut x.D q g B)
    (a : Hit n x.points q X) (b : Hit n x.points q Y)
    (u : 4*Z.cap*(1+sz X)^2 < (B:ℤ)*q^2) (v : 4*Z.cap*(1+sz Y)^2 < (B:ℤ)*q^2) :
    Z.read X = Z.read Y := by
  by_contra ne
  have j : (sz X + sz Y)^2 ≤ 2*(1+sz X)^2 + 2*(1+sz Y)^2 := by
    nlinarith only [sz_nonneg X,sz_nonneg Y,sq_nonneg (sz X - sz Y)]
  linarith only [u,v,Z.separation s a b ne,mul_le_mul_of_nonneg_left j (Z.cap_pos x.good).le]

theorem Probe.shared (Z : Probe n x.D x.A) (s : Cut x.D q g B) (s' : Cut x.D r a b)
    (u : Hit n x.points q X) (v : Hit n x.points r Y) (c : B.Coprime b)
    (l : 1 < B) (e : Z.read X = Z.read Y) :
    (B:ℤ)^2*b^2 ≤ Z.cap*(1+sz X)^2 := by
  have co : IsCoprime (B:ℤ) (b:ℤ) := by simpa [Int.isCoprime_iff_nat_coprime] using c
  have j := Z.dvd s' v
  rw [←e] at j
  exact (Int.le_of_dvd (Z.pos s u l) (co.pow.mul_dvd (Z.dvd s u) j)).trans (Z.upper x.good X)

#print axioms Probe.separation
#print axioms Probe.equal
#print axioms Probe.shared

end
end ThreeCubesResearch.HA
