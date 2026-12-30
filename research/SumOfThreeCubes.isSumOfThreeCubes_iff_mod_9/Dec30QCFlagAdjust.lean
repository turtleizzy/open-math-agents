import Dec30QCFlagRound
import Dec26GridCriterion

/-! A short norm multiplier with a freely prescribed class modulo 3 when the original modulus is prime to 3. -/
namespace ThreeCubesResearch.QC

namespace Flag
open EisensteinResidual QuadraticAlgebra

open NormGrid

def scaledInv (n : ℤ) (B G : Vec Eis) (q b : Eis) : Vec Eis :=
  sc (star q*star b) (mul (n:Eis) G (adj (n:Eis) B))

theorem rescale (n : ℤ) (B G V : Vec Eis) {q b : Eis} (h : N (n:Eis) B=q*b) :
    sc (q.norm:Eis) (minus (sc (b.norm:Eis) G) 3 (mul (n:Eis) V B)) =
    mul (n:Eis) (minus (scaledInv n B G q b) (3*(q.norm:Eis)) V) B := by
  have e : mul (n:Eis) (scaledInv n B G q b) B =
      sc (q.norm:Eis) (sc (b.norm:Eis) G) := by
    rw [scaledInv,mul_sc,adj_cancel,h,norm_eis,norm_eis]
    apply Vec.ext <;> simp only [sc] <;> ring
  rw [show mul (n:Eis) (minus (scaledInv n B G q b) (3*(q.norm:Eis)) V) B =
      minus (mul (n:Eis) (scaledInv n B G q b) B) (3*(q.norm:Eis)) (mul (n:Eis) V B)
      by apply Vec.ext <;> simp only [minus,mul] <;> ring,e]
  apply Vec.ext <;> simp only [sc,minus] <;> ring

theorem adjusted {n x : ℤ} {b : Eis} (hn : ¬∃ a : ℤ, a^3=n)
    (he : b.re^3+b.im^3+x^3=n) (G : Vec Eis) :
    ∃ (q : Eis) (S : Vec Eis), q.norm ≤ qBound n ∧
      b ∣ ev (x:Eis) (minus (sc (b.norm:Eis) G) 3 S) ∧
      N (n:Eis) (minus (sc (b.norm:Eis) G) 3 S)=q*b := by
  obtain ⟨q₀,_,B,s,_,hl,hb,hs,hn',hu,_,_,_,_,hd⟩ := short_lift hn he
  have hm := EisensteinResidual.norm_pos hl.nonzero
  have nb : b ≠ 0 := by rintro rfl; exact hn ⟨x,by simpa using he⟩
  have eq : (n:Eis)-(x:Eis)^3=b*(star b*((b.re+b.im:Eis))) := by
    rw [←_root_.mul_assoc,←norm_eis,←Int.cast_pow,←Int.cast_sub,←Int.cast_add,←Int.cast_mul]
    congr 1
    rw [←he,pair_cube]
    ring
  have dv : b ∣ (n:Eis)-(x:Eis)^3 := ⟨_,eq⟩
  obtain ⟨V,hv⟩ := round_box (scaledInv n B G q₀ b) hm hs
  let C := minus (sc (b.norm:Eis) G) 3 (mul (n:Eis) V B)
  have dc : b ∣ ev (x:Eis) C := by
    have d : b ∣ ev (x:Eis) (mul (n:Eis) V B) := by
      rw [eval_mul]
      exact dvd_add (dvd_mul_of_dvd_right hd _) (dvd_mul_of_dvd_left dv _)
    have e : ev (x:Eis) C=b*(star b*ev (x:Eis) G)-3*ev (x:Eis) (mul (n:Eis) V B) := by
      unfold C
      rw [norm_eis]
      simp only [ev,minus,sc]
      ring
    rw [e]
    exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right d _)
  obtain ⟨q,hq⟩ := divides_norm dv dc
  rw [_root_.mul_comm] at hq
  refine ⟨q,mul (n:Eis) V B,?_,dc,hq⟩
  apply bounded_rescale hm hs hn' hu hb hv
  have t := congrArg (N (n:Eis)) (rescale n B G V hl.col)
  rw [norm_sc,NormGrid.norm_mul,hl.col] at t
  apply mul_right_cancel₀ nb
  rw [_root_.mul_assoc,←hq]
  convert t using 1
  ring

#print axioms rescale
#print axioms adjusted

end Flag

end ThreeCubesResearch.QC
