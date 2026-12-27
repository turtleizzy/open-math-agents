import Dec27MxReady

/-! For a fixed nonzero frame, all simultaneous congruences imply
arbitrarily good matrix approximations with the exact frame. -/
namespace ThreeCubesResearch.GUCone.Approx.Fixed
open Dec26GCMatrix Matrix

variable {n k X Y Z m A u N : ℤ}

theorem Ready.realize (s : Ready n k N X Y Z)
    (hm : 1 < m) (na : A≠0) (ha : Supported m A)
    (cu : IsCoprime m u) (eh : -(X+Y)=A*u) (dN : A*m∣N) (sn : Supported m N) :
    Family n m 1 X Y Z k := by
  let G := s.h+(s.z+s.r)
  have sm := ha.mul (support_self m)
  have nM : A*m≠0 := mul_ne_zero na (by omega)
  have hh := s.hmod.of_dvd dN
  have ea : A∣s.h := (hh.of_dvd (dvd_mul_right _ _)).dvd_iff.mpr ⟨u,eh⟩
  obtain ⟨J,ej⟩ := ea
  have cj : IsCoprime (A*m) J := by
    rw [ej,eh] at hh
    exact sm (coprime_mod (Int.ModEq.mul_left_cancel' na hh) cu)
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
    s.row.coprime ((dvd_mul_left _ _).trans en) nj (sn cj.of_mul_left_right) s.clean
  have ng : A*m∣G := by
    apply Int.modEq_zero_iff_dvd.mp
    refine (hh.add ((s.zmod.add s.rmod).of_dvd dN)).trans ?_
    apply from_eq
    ring
  have av : A∣s.v := by
    apply (s.vmod.of_dvd ((dvd_mul_right _ _).trans dN)).dvd_iff.mpr
    exact ⟨-X*u,by linear_combination -X*eh⟩
  intro L
  obtain ⟨a,hl,hna,hz⟩ := choose_a nM nj cj cz s.v (2 * |s.h| * |L| + 1)
  obtain ⟨i,t,hi,ht,dt⟩ := make_lift hna ng av cj na cz en (by unfold G;rw [ej]) hz
  rw [←ej] at hi ht
  let y := 2*G-s.h+a-t+i
  have hd : IsCoprime (A*m) 1 := ⟨0,1,by ring⟩
  have eh1 : 1*s.h ≡ -(X+Y) [ZMOD A*m] := by simpa only [one_mul] using hh
  have ev1 : 1^2*s.v ≡ X*(X+Y) [ZMOD A*m] := by simpa using s.vmod.of_dvd dN
  have hb : 1*y ≡ Y [ZMOD m] :=
    second_entry hd cj.of_mul_left_right na ej eh1 ev1 ng hna dt hi rfl
  have hp := s.row.point s.norm
  have hu := produce nh s.norm hp (show G=s.h+(s.z+s.r) from rfl) hi ht
    (show y=2*G-s.h+a-t+i from rfl)
  have dm : m∣A*m := dvd_mul_left _ _
  exact ⟨t,_,hu.1,hu.2,recover (eh1.of_dvd dm) (by simpa using s.zmod.of_dvd (dm.trans dN))
    (dm.trans ng) (dm.trans hna) ((dvd_pow_self m (by decide : 2≠0)).trans dt) hb,
    dt,large_trace ht hl⟩

theorem factor (hm : 1 < m) (nk : k≠0) (e : K X Y Z ≡ k [ZMOD k*m]) :
    ∃ A u : ℤ, A≠0 ∧ Supported m A ∧ IsCoprime m u ∧ -(X+Y)=A*u ∧ A∣k := by
  obtain ⟨i,hi⟩ := e.symm.dvd
  have ek : K X Y Z=k*(1+m*i) := by linear_combination hi
  have ck : IsCoprime m (1+m*i) := ⟨-i,1,by ring⟩
  have ne : 1+m*i≠0 := by
    intro h
    have hu : IsUnit m := ck.isUnit_of_dvd (h ▸ dvd_zero _)
    rw [Int.isUnit_iff] at hu
    omega
  have nz : K X Y Z≠0 := ek.symm ▸ mul_ne_zero nk ne
  obtain ⟨A,u,eh,ha,cu⟩ := part m (left_ne_zero_of_mul (show -(X+Y)*_≠0 from nz))
  have nh : -(X+Y)≠0 := left_ne_zero_of_mul (show -(X+Y)*_≠0 from nz)
  refine ⟨A,u,left_ne_zero_of_mul (by rwa [←eh]),ha,cu,eh,(ha ck).dvd_of_dvd_mul_right ?_⟩
  rw [←ek]
  exact dvd_mul_of_dvd_left ⟨u,eh⟩ _

#print axioms Ready.realize
end ThreeCubesResearch.GUCone.Approx.Fixed
