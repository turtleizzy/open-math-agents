import UniformPrimeProgressions
import TangentDirectionCRT
import TangentConeVertex

/-! A prescribed local tangent direction at one global center is enough
for arbitrarily large primes in the requested residue class. -/
namespace ThreeCubesResearch.UniformPrimeProgressions
open CubicPath TangentPencil TangentLifts PrimeDenominatorClasses

def Conclusion (n : ℤ) (M : ℕ) (r : ℤ) (L : ℕ) : Prop :=
  ∃ (p : ℕ) (W : Point ℤ), p.Prime ∧ L<p ∧ (p:ZMod M)=r ∧ W 3=(p:ℤ) ∧
    On n W ∧ ∃ i : Fin 3, ¬ (p:ℤ)∣W i.castSucc

theorem zero_target {M : ℕ} (hM : M≠0) {r : ℤ} (hr : IsCoprime (M:ℤ) r) (L : ℕ) :
    Conclusion 0 M r L := by
  let : NeZero M := ⟨hM⟩
  have hu : IsUnit (r:ZMod M) := (ZMod.coe_int_isUnit_iff_isCoprime ..).2 hr
  obtain ⟨p,hL,hp,hpM⟩ := Nat.forall_exists_prime_gt_and_eq_mod hu L
  let W : Point ℤ := ![1,-1,0,(p:ℤ)]
  refine ⟨p,W,hp,hL,hpM,rfl,by change (1:ℤ)^3+(-1)^3+0^3=0*(p:ℤ)^3; ring,0,?_⟩
  simpa [W] using (show ¬(p:ℤ)∣1 from
    fun h => (Int.prime_iff_natAbs_prime.2 (by simpa using hp)).not_isUnit (isUnit_of_dvd_one h))

theorem cone_pencil_of_center_residue {n : ℤ} {M : ℕ} (hM : M≠0)
    {r e : ℤ} (he6 : IsCoprime (6:ℤ) e) (heM : (e:ZMod M)=r)
    (P : Point ℤ) (hp : On n P) (hd : P 3≠0) (hp0 : P 0≠0)
    (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2)
    (hprim : PrimitiveNumerators P) (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (g : ℕ) (hg : g=1 ∨ g=3) (hPg : IsCoprime (g:ℤ) (P 3))
    {q : ℕ} (hq : q.Prime) (hqD : (q:ℤ)∣P 3) (hqm : q.Coprime (g*(6*M)))
    (U : Point (ZMod (g*(6*M)))) (hU : mix (n:ZMod _) (reduce _ P) U=0)
    (hu3 : U 3=0) (hden : third (n:ZMod _) (reduce _ P) U 3=(g:ZMod _)*(e:ZMod _))
    : HasConePencil n M r := by
  let m := g*(6*M)
  let : Fact q.Prime := ⟨hq⟩
  have g0 : g≠0 := by omega
  have gZ : (g:ℤ)≠0 := by exact_mod_cast g0
  have hm : m≠0 := Nat.mul_ne_zero g0 (Nat.mul_ne_zero (by decide) hM)
  have hq3 : (3:ZMod q)≠0 := by
    intro hz
    have k : q∣3 := (ZMod.natCast_eq_zero_iff ..).1 (by simpa using hz)
    have dq : q∣g*(6*M) := k.trans (by refine ⟨2*g*M,?_⟩; ring)
    exact hq.not_dvd_one (hqm.dvd_of_dvd_mul_left (by simpa using dq))
  have pr : Prime (q:ℤ) := Int.prime_iff_natAbs_prime.2 (by simpa using hq)
  let Q := reduce q P
  have qD : Q 3=0 := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).2 hqD
  have nn (i : Fin 3) : Q i.castSucc≠0 :=
    fun hz => pr.not_isUnit ((hc i).isUnit_of_dvd' hqD ((ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 hz))
  have qS : On (n:ZMod q) Q := by
    simpa [On,Q,reduce] using congrArg (Int.castRingHom (ZMod q)) hp
  let V : Point (ZMod q) := ![Q 1^2,-Q 0^2,0,0]
  obtain ⟨hv,hvd,i,hvn⟩ := auxiliary_direction (n:ZMod q) Q qS qD (nn 0) (nn 1) (nn 2) hq3
  obtain ⟨W,hW,hw0,wm,wq⟩ := TangentDirectionCRT.two hm hq.ne_zero hqm.symm n P hprim U V hU hv hu3 rfl
  let B := third n P W
  have bd : B 3=surface n W*P 3 := by simp [B,third,hw0]
  have em : ((B 3:ℤ):ZMod m)=(g:ZMod m)*(e:ZMod m) := by
    have z := congrFun (reduce_third m n P W) 3
    rw [wm] at z
    exact z.trans hden
  have dm : (m:ℤ)∣B 3-(g:ℤ)*e := (ZMod.intCast_zmod_eq_zero_iff_dvd ..).1 (by
    push_cast; rw [em,sub_self])
  obtain ⟨k,hk⟩ := dm
  have eq : B 3=(g:ℤ)*(e+(6*(M:ℤ))*k) := by
    dsimp only [m] at hk
    push_cast at hk
    linear_combination hk
  have dg : (g:ℤ)∣surface n W := hPg.dvd_of_dvd_mul_right (bd ▸ ⟨_,eq⟩)
  have g3 : (g:ℤ)∣3 := by rcases hg with rfl|rfl <;> decide
  have div (j : Fin 4) : (g:ℤ)∣B j :=
    dvd_sub (dvd_mul_of_dvd_left dg _) (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left g3 _) _)
  choose A hA using div
  have ha : A 3=e+6*M*k := mul_left_cancel₀ gZ ((hA 3).symm.trans eq)
  have ha6 : IsCoprime (A 3) 6 := by
    apply IsCoprime.symm
    apply (ZMod.coe_int_isUnit_iff_isCoprime (A 3) 6).1
    have ct : ((A 3:ℤ):ZMod 6)=e := by
      rw [ha]; push_cast
      rw [show (6:ZMod 6)=0 by decide]; simp
    rw [ct]
    exact (ZMod.coe_int_isUnit_iff_isCoprime ..).2 he6
  have haM : ((A 3:ℤ):ZMod M)=r := by
    rw [ha]; push_cast; simp [heM]
  have hqg : ¬(q:ℤ)∣(g:ℤ) := by
    intro hz
    have qq : q∣g := by exact_mod_cast hz
    exact hq.not_dvd_one (hqm.dvd_of_dvd_mul_left (by simpa using qq.trans (dvd_mul_right _ (6*M))))
  have qa : (q:ℤ)∣A 3 := by
    apply (pr.dvd_mul.mp ?_).resolve_left hqg
    rw [← hA 3,bd]
    exact dvd_mul_of_dvd_right hqD _
  have nq : ¬(q:ℤ)∣A i.castSucc := by
    intro hh
    have zz := (ZMod.intCast_zmod_eq_zero_iff_dvd (B i.castSucc) q).2 (hA i.castSucc ▸ dvd_mul_of_dvd_right hh _)
    have z := congrFun (reduce_third q n P W) i.castSucc
    rw [wq] at z
    exact hvn (z.symm.trans zz)
  have hF : surface n W≠0 := by
    intro z
    rw [z,zero_mul] at bd
    have bz : A 3=0 := (mul_eq_zero.mp ((hA 3).symm.trans bd)).resolve_left gZ
    have bad := bz ▸ ha6
    norm_num [Int.isCoprime_iff_gcd_eq_one] at bad
  obtain ⟨h,hh⟩ : (g:ℤ)∣6 := g3.trans (by decide)
  refine ⟨A,pencil_at_tangent hp hd hp0 h01 h02 h12 hprim hc hW hw0 hF hh.symm
    (_root_.funext hA) ha6 ⟨i,fun d => nq (qa.trans d)⟩ haM,?_⟩
  intro p prime target unit
  exact TangentConeVertex.endpoint hp hprim hg hw0 (_root_.funext hA) hPg prime target unit

theorem pencil_of_center_residue {n : ℤ} {M : ℕ} (hM : M≠0)
    {r e : ℤ} (he6 : IsCoprime (6:ℤ) e) (heM : (e:ZMod M)=r)
    (P : Point ℤ) (hp : On n P) (hd : P 3≠0) (hp0 : P 0≠0)
    (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2)
    (hprim : PrimitiveNumerators P) (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (g : ℕ) (hg : g=1 ∨ g=3) (hPg : IsCoprime (g:ℤ) (P 3))
    {q : ℕ} (hq : q.Prime) (hqD : (q:ℤ)∣P 3) (hqm : q.Coprime (g*(6*M)))
    (U : Point (ZMod (g*(6*M)))) (hU : mix (n:ZMod _) (reduce _ P) U=0)
    (hu3 : U 3=0) (hden : third (n:ZMod _) (reduce _ P) U 3=(g:ZMod _)*(e:ZMod _))
    : HasPencil n M r :=
  (cone_pencil_of_center_residue hM he6 heM P hp hd hp0 h01 h02 h12 hprim hc g hg hPg hq hqD
    hqm U hU hu3 hden).forget

theorem of_center_residue (pv : TranslatedPrimeValues) {n : ℤ} {M : ℕ} (hM : M≠0)
    {r e : ℤ} (hr : IsCoprime (M:ℤ) r) (he6 : IsCoprime (6:ℤ) e) (heM : (e:ZMod M)=r)
    (P : Point ℤ) (hp : On n P) (hd : P 3≠0) (hp0 : P 0≠0)
    (h01 : P 0^2≠P 1^2) (h02 : P 0^2≠P 2^2) (h12 : P 1^2≠P 2^2)
    (hprim : PrimitiveNumerators P) (hc : ∀ i : Fin 3, IsCoprime (P 3) (P i.castSucc))
    (g : ℕ) (hg : g=1 ∨ g=3) (hPg : IsCoprime (g:ℤ) (P 3))
    {q : ℕ} (hq : q.Prime) (hqD : (q:ℤ)∣P 3) (hqm : q.Coprime (g*(6*M)))
    (U : Point (ZMod (g*(6*M)))) (hU : mix (n:ZMod _) (reduce _ P) U=0)
    (hu3 : U 3=0) (hden : third (n:ZMod _) (reduce _ P) U 3=(g:ZMod _)*(e:ZMod _))
    (L : ℕ) : Conclusion n M r L := by
  exact primes_of_pencil pv hM hr (pencil_of_center_residue hM he6 heM P hp hd hp0 h01 h02 h12 hprim hc g hg hPg hq hqD hqm U hU hu3 hden) L

#print axioms zero_target
#print axioms of_center_residue
end ThreeCubesResearch.UniformPrimeProgressions
