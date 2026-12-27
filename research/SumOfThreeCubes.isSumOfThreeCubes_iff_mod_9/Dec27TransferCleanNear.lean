import Dec27TransferPathNear
import Dec27TransferClean

/-! One fixed cofactor, primitive representations, and arbitrary relative accuracy. -/
namespace ThreeCubesResearch.ResidualTransfer
open EisensteinResidual QuadraticAlgebra

variable {P Q M N l : ℕ} {K b Y d T c : ℤ} {A C : Eis} {F : ℕ → Eis}

theorem Clean.move {S : ℕ} (h : Clean b Q M Y d (F 0*A)) (p : Path b c S M l F)
    (cp : IsCoprime (F 0).norm A.norm) (i : ℕ) : Clean b Q M Y d (F i*A) := by
  have e : (F i*A).norm=(F 0*A).norm := by rw [map_mul,map_mul,p.norm]
  have rel := ((p.rel i).trans (p.rel 0).symm).mul (Rel.refl A)
  have pa : Primitive A := by
    have v : IsCoprime (F 0*A) (star (F 0*A)) := h.primitive
    rw [star_mul] at v
    exact (v.of_isCoprime_of_dvd_left (dvd_mul_left _ _)).of_isCoprime_of_dvd_right (dvd_mul_right _ _)
  exact ⟨⟨h.input,h.cofactor,by rw [e];exact h.factor,by rw [e];exact h.eq,
    (rel.1.add rel.2).trans h.mark⟩,(p.prim i).mul pa (by rw [p.norm];exact cp),
    by rw [e];exact h.coprime⟩

theorem Reserve.near (r : Range b P M) (s : Reserve b Q M K)
    (r' : Range b Q N) (dv : M∣N) (h : Level b) (ht : 1≤T) (L : ℤ) :
    ∃ d Y : ℤ, d∣K ∧ L<Y ∧ ∃ C : Eis, Clean b Q M Y d C ∧ T^2*ell C^2≤C.norm := by
  let l := (24*(8*T+1)*T).natAbs+1
  have hl : 24*(8*T+1)*T<(l:ℤ) := by unfold l;omega
  obtain ⟨F,hf⟩ := paths r (show 1≤8*T+1 by omega) (max Q K.natAbs) l
  have g := hf.good.weaken (le_max_left Q K.natAbs)
  have co := hf.good.separate s.good.pos.ne' (le_max_right Q K.natAbs)
  obtain ⟨d,Y,hd,hy,A,cp,a⟩ := s.clean r' dv h g (hf.prim 0) co L
  have e (j : ℕ) : (F j*A).norm=(F 0*A).norm := by rw [map_mul,map_mul,hf.norm]
  obtain ⟨j,_,hh⟩ := path_near (F:=fun j => F j*A) ht hl e (fun j hj => (hf.edge j hj).mul A)
  exact ⟨d,Y,hd,hy,F j*A,a.move hf cp j,by rw [e];exact hh⟩

theorem clean_approx (r : Range b P M) (h : Level b) :
    ∃ d : ℤ, Good b P d ∧ ∀ T L : ℤ, 1≤T →
      ∃ Y : ℤ, L<Y ∧ ∃ C : Eis, Clean b P M Y d C ∧ T^2*ell C^2≤C.norm := by
  obtain ⟨Q,N,pq,dv,r',K,s⟩ := reserve r
  let R (d j : ℤ) := ∃ Y : ℤ, j<Y ∧ ∃ C : Eis, Clean b P M Y d C ∧ j^2*ell C^2≤C.norm
  have select (L : ℤ) : ∃ d j : ℤ, 0<d ∧ d≤K ∧ L<j ∧ R d j := by
    let j := max 0 L+1
    obtain ⟨d,Y,dd,hy,C,a,hh⟩ := s.near r r' dv h (show 1≤j by unfold j;omega) j
    exact ⟨d,j,a.cofactor.pos,Int.le_of_dvd s.good.pos dd,by unfold j;omega,Y,hy,C,a.weaken pq,hh⟩
  obtain ⟨d,hd⟩ := frequent select
  obtain ⟨_,_,_,_,_,a,_⟩ := hd 0
  refine ⟨d,a.cofactor,?_⟩
  intro T L ht
  obtain ⟨j,hj,Y,hy,C,m,w⟩ := hd (max T L)
  have hh := pow_le_pow_left₀ (by omega : 0≤T) (by omega : T≤j) 2
  exact ⟨Y,by omega,C,m,(mul_le_mul_of_nonneg_right hh (sq_nonneg _)).trans w⟩

#print axioms clean_approx

end ThreeCubesResearch.ResidualTransfer
