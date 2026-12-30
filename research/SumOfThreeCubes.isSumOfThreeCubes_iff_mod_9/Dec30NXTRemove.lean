import Dec30NXTLabels

/-! Avoid all of finitely many global cube classes on one conic, retaining a prescribed local condition. -/

namespace ThreeCubesResearch.NX

set_option maxHeartbeats 2000000

namespace Toric

variable {n a b c d : ℤ} {P : Test}

theorem sum_dvd {M x y z : ℤ} (h : M ∣ x-y) (k : M ∣ y-z) :
    M ∣ x-z := by
  rw [show x-z=x-y+(y-z) by ring]
  exact dvd_add h k

theorem Mixed.remove (p : Mixed n a b c d) (hn : n≠0) (V : Stable P)
    (hp : P a b c d) (bad : Finset ℚ) (H : ℤ) :
    ∃ A B C D, Mixed n A B C D ∧ P A B C D ∧ A*D<0 ∧
      rat D C=rat d c ∧ H < |C| ∧ Free bad A C := by
  obtain ⟨u,v,hu,hv,hr⟩ := p.frame
  obtain ⟨M,hm,hM⟩ := V.neighborhood hp
  obtain ⟨K,hk,move⟩ := bounded_orbit hn hu hv hm
  let S : ℤ → Prop := fun t =>
    ∃ A B C D, Mixed n A B C D ∧ v*D=u*C ∧
      M ∣ A-a ∧ M ∣ B-b ∧ M ∣ C-c ∧ M ∣ D-d ∧ |C|=t
  have j : ∀ t, S t → ∃ g, S g ∧ t<g ∧ g≤K*t := by
    rintro _ ⟨A,B,C,D,p,e,i,j,k,l,rfl⟩
    obtain ⟨x,y,z,w,q,r,f,g,h,m,o,u⟩ := move p e
    exact ⟨|z|,⟨_,_,_,_,q,r,sum_dvd f i,sum_dvd g j,sum_dvd h k,sum_dvd m l,rfl⟩,o,u⟩
  have cn := (p.row.nz p.dn).2.2
  obtain ⟨x,y,z,w,q,e,i,f,g,h,hi⟩ := p.through hn hm (max H (v^9*n^6*K^bad.card))
  have eq : v*w=u*z := by
    apply mul_left_cancel₀ cn
    linear_combination v*e+z*hr
  have base : S |z| := ⟨_,_,_,_,q,eq,i,f,g,h,rfl⟩
  obtain ⟨_,⟨A,B,C,D,r,s,I,J,L,E,rfl⟩,lim,_,free⟩ :=
    escape (show 0<v^9*n^6 by positivity) hk S (Carries n u v) j
      (fun _ _ _ _ _ lt i k => separated hn hu hv lt i k)
      bad base (max_lt_iff.mp hi).2
  have good := hM _ _ _ _ I J L E
  have cn' := (r.row.nz r.dn).2.2
  have same : rat D C=rat d c := by
    unfold rat
    field_simp
    norm_cast
    apply mul_left_cancel₀ hv.ne'
    linear_combination c*s - C*hr
  have large := (max_lt_iff.mp hi).1.trans_le lim
  rcases r.brother with ha|hb
  · exact ⟨A,B,C,D,r,good,ha,same,large,
      fun t ht y => free t ht ⟨_,_,_,_,r,ha,s,rfl,y⟩⟩
  exact ⟨B,A,C,D,r.swap,V.swap good,hb,same,large,
    fun t ht y => free t ht ⟨_,_,_,_,r.swap,hb,s,rfl,y⟩⟩

#print axioms Mixed.remove
end Toric

end ThreeCubesResearch.NX
