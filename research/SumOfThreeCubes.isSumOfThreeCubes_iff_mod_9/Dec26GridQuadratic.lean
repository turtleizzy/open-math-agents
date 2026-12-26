import Dec26GridCubic
import EisensteinResidual

/-! Relative norms along the two sides of the cubic and Eisenstein extensions. -/

namespace ThreeCubesResearch.NormGrid
open EisensteinResidual QuadraticAlgebra

def conj (B : Vec Eis) : Vec Eis := ⟨star B.r,star B.s,star B.t⟩

def liftE (A : Vec ℤ) : Vec Eis := ⟨A.r,A.s,A.t⟩

def polar (a b : Eis) : ℤ := 2*a.re*b.re - a.re*b.im - a.im*b.re + 2*a.im*b.im

def R (n : ℤ) (B : Vec Eis) : Vec ℤ :=
  ⟨B.r.norm+n*polar B.s B.t, polar B.r B.s+n*B.t.norm, polar B.r B.t+B.s.norm⟩

theorem polar_cast (a b : Eis) : (polar a b : Eis) = a*star b + b*star a := by
  obtain ⟨e,f⟩ := a
  obtain ⟨c,d⟩ := b
  apply QuadraticAlgebra.ext <;>
    simp only [polar, re_intCast,im_intCast,re_add,im_add,re_mul,im_mul,star_mk,
      Int.cast_id] <;> ring

theorem norm_eis (a : Eis) : (a.norm:Eis) = a * star a := by
  simpa using algebraMap_norm_eq_mul_star a

theorem R_cast (n : ℤ) (B : Vec Eis) :
    liftE (R n B) = mul (n:Eis) B (conj B) := by
  apply Vec.ext <;> simp only [liftE,R,mul,conj,Int.cast_add,Int.cast_mul,
    norm_eis,polar_cast] <;> ring

theorem norm_conj (n : ℤ) (B : Vec Eis) :
    N (n:Eis) (conj B) = star (N (n:Eis) B) := by
  simp only [N,conj,star_sub,star_add,star_mul,star_pow,star_intCast,star_ofNat]
  ring

theorem norm_R (n : ℤ) (B : Vec Eis) :
    N n (R n B) = (N (n:Eis) B).norm := by
  apply Int.cast_injective (α:=Eis)
  have h (A : Vec ℤ) : ((N n A : ℤ):Eis) = N (n:Eis) (liftE A) := by
    simp [N,liftE]
  rw [h,R_cast,norm_mul,norm_conj, norm_eis]

theorem ev_cast (z : ℤ) (A : Vec ℤ) : ((ev z A : ℤ):Eis) = ev (z:Eis) (liftE A) := by
  simp [ev,liftE]

theorem ev_conj (z : ℤ) (B : Vec Eis) : ev (z:Eis) (conj B) = star (ev (z:Eis) B) := by
  simp only [ev,conj,star_add,star_mul,star_pow,star_intCast]
  ring

theorem cast_dvd {u v : ℤ} (h : (u:Eis) ∣ (v:Eis)) : u ∣ v := by
  obtain ⟨q,hq⟩ := h
  exact ⟨q.re, by simpa [re_mul] using congrArg re hq⟩

theorem cast_norm_dvd {n z : ℤ} {C : Eis} (h : C.norm ∣ n-z^3) :
    (C.norm:Eis) ∣ (n:Eis)-(z:Eis)^3 := by
  rw [← Int.cast_pow,← Int.cast_sub]
  exact map_dvd (Int.castRingHom Eis) h

theorem R_dvd {n z : ℤ} {B : Vec Eis} {C : Eis}
    (h : C.norm ∣ n-z^3) (hb : C ∣ ev (z:Eis) B) :
    C.norm ∣ ev z (R n B) := by
  apply cast_dvd
  rw [ev_cast,R_cast,eval_mul,ev_conj,← norm_eis]
  exact dvd_add (map_dvd (Int.castRingHom Eis) (map_dvd (norm (R:=ℤ) (a:=-1) (b:=-1)) hb))
    (dvd_mul_of_dvd_left (cast_norm_dvd h) _)

theorem N_dvd {n z : ℤ} {B : Vec Eis} {C : Eis}
    (h : C.norm ∣ n-z^3) (hb : C ∣ ev (z:Eis) B) :
    C ∣ N (n:Eis) B := by
  apply divides_norm _ hb
  apply dvd_trans _ (cast_norm_dvd h)
  rw [norm_eis]
  exact dvd_mul_right _ _

#print axioms norm_R
#print axioms R_dvd
end ThreeCubesResearch.NormGrid
