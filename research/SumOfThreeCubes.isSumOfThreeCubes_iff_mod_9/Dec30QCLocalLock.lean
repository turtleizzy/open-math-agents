import Dec30QCLocalAdvance

/-! Uniformly bounded rational reconstructions at arbitrary precision determine a rational local point. -/
namespace ThreeCubesResearch.QC

namespace Local
noncomputable section
open Stride FX.Mesh DyadicCount Return
variable {n D E F K H x y z t u w l m : ℤ} {A P M U V W R N v : Vec}
variable {p q a b c d f g h i j k r s : ℕ} {T : ℕ → Vec}

theorem move (row : Row n T) (hp : p.Prime)
    (u : Raw p i h (atDepth T p j) A D) (s : k ≤ i) (r : k ≤ j) :
    Raw p k h (atDepth T p k) A D :=
  ⟨u.nz,u.fd,u.fa,(u.near.down s).trans ((deeper row hp r).scale _)⟩

theorem lock (row : Row n T) (hp : p.Prime)
    (u : ∀ j, ∃ A D, Raw p j h (atDepth T p j) A D) : Rotor.RationalAt T p := by
  let i := 2*h+2
  obtain ⟨A,D,a⟩ := u i
  refine ⟨D,A,a.nz,?_⟩
  intro j r
  let k := i+h+j
  obtain ⟨P,E,b⟩ := u k
  have ik : i ≤ k := by unfold k;omega
  have c := a.near.chord (move row hp b ik ik).near
  have f : D • P=E • A := by
    ext v
    apply sub_eq_zero.mp
    exact (((b.fa.scale a.fd).sub (a.fa.scale b.fd)) v).cut (by unfold i;omega : _ < i) (c v)
  have z := b.near.scale D
  rw [f,smul_smul,mul_comm D E,← smul_smul] at z
  have w : Near p j A (D • atDepth T p k) := by
    apply Near.of_dvd
    intro u
    apply b.fd.cancel b.nz (by unfold k;omega : h+j ≤ k)
    rw [mul_sub]
    exact z.dvd u
  exact (w.trans ((deeper row hp (by unfold k;omega : j ≤ k)).scale D)).dvd r

#print axioms lock
end
end Local

end ThreeCubesResearch.QC
