import Dec27MxEntries
import Dec27MxInput

/-! An integral realization with arbitrarily large trace and prescribed
entrywise reduction. -/
namespace ThreeCubesResearch.GUCone.Approx
open Dec26GCMatrix Matrix

def Family (n m D X Y Z k : ℤ) : Prop :=
  ∀ L : ℤ, ∃ (t : ℤ) (U : Mat), test n t U ∧ (frame U).det= -k ∧
    Match m D X Y Z U ∧ m^2∣t ∧ L < |t|

variable {n m D A u X Y Z b B : ℤ}

theorem realize (hm : 1 < m) (na : A≠0) (ha : Supported m A)
    (cu : IsCoprime m u) (eh : -(X+Y)=A*u) (hd : IsCoprime m D)
    (s : IntegralRow n (A*m) D Z (X+Y-Z) (X*(X+Y)) (-(X+Y)) b B) :
    Family n m D X Y Z (b*s.p) := by
  let N := A*m
  let G := s.h+(s.z+s.r)
  have sm : Supported m N := ha.mul (support_self _)
  have nN : N≠0 := mul_ne_zero na (by omega)
  have cm := sm hd
  have hh := s.hmod
  have ea : A∣s.h := by
    apply (ha hd).dvd_of_dvd_mul_left
    exact (hh.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr ⟨u,eh⟩
  obtain ⟨J,ej⟩ := ea
  have cj : IsCoprime N J := by
    have em : D*J ≡ u [ZMOD m] := by
      apply Int.ModEq.mul_left_cancel' na
      rwa [ej,eh,mul_left_comm] at hh
    exact sm (coprime_mod em cu).of_mul_right_right
  have nj : J≠0 := by
    intro he
    have h : IsUnit m := cj.of_mul_left_right.isUnit_of_dvd (he ▸ dvd_zero _)
    rw [Int.isUnit_iff] at h
    omega
  have nh : s.h≠0 := by rw [ej];exact mul_ne_zero na nj
  have en : A*J∣Norm (s.z+s.r) s.z s.v := by
    rw [←s.norm,←ej]
    exact dvd_mul_left _ _
  have cz : IsCoprime J s.z :=
    s.row.coprime ((dvd_mul_left _ _).trans en) nj cj s.clean
  have ng : N∣G := by
    apply cm.dvd_of_dvd_mul_left
    apply Int.modEq_zero_iff_dvd.mp
    unfold G
    rw [mul_add D s.h,mul_add D s.z]
    refine (hh.add (s.zmod.add s.rmod)).trans ?_
    apply from_eq
    ring
  have av : A∣s.v := by
    apply (ha hd).pow_right.dvd_of_dvd_mul_left
    apply (s.vmod.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr
    exact ⟨-X*u,by linear_combination -X*eh⟩
  intro L
  obtain ⟨a,hl,hna,hz⟩ := choose_a nN nj cj cz s.v (2 * |s.h| * |L| + 1)
  obtain ⟨i,t,hi,ht,dt⟩ := make_lift hna ng av cj na cz en (by unfold G;rw [ej]) hz
  rw [←ej] at hi ht
  let y := 2*G-s.h+a-t+i
  have hb : D*y ≡ Y [ZMOD m] :=
    second_entry cm cj.of_mul_left_right na ej hh s.vmod ng hna dt hi rfl
  have hp := s.row.point s.norm
  have hu := produce nh s.norm hp (show G=s.h+(s.z+s.r) from rfl) hi ht
    (show y=2*G-s.h+a-t+i from rfl)
  have dm : m∣N := dvd_mul_left _ _
  exact ⟨t,_,hu.1,hu.2,recover (hh.of_dvd dm) (s.zmod.of_dvd dm)
    (dm.trans ng) (dm.trans hna) ((dvd_pow_self m (by decide : 2≠0)).trans dt) hb,
    dt,large_trace ht hl⟩

#print axioms realize
end ThreeCubesResearch.GUCone.Approx
