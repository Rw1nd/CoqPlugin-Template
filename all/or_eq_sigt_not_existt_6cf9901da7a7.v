(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_66_theories_Data_Eq_UIP_trans.v
   Target lemma: existT_inj_fixed_index
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6cf9901da7a7.
Require Import Coq.Init.Logic.

Require Import Coq.Init.Specif.

Section UIP_Trans.

Variable A : Type.

Definition uip_prop_trans (dec : forall x y : A, x = y \/ x <> y)
  {x : A} : forall {y : A} (pf pf' : x = y), pf = pf' :=
  let comp :=
    fun (x y y' : A) (eq1 : x = y) (eq2 : x = y') =>
    eq_ind x (fun a : A => a = y') eq2 y eq1 in
  let eq_dec := dec x in
  let nu :=
    fun (y : A) (u : x = y) =>
    match eq_dec y with
    | or_introl eqxy => eqxy
    | or_intror neqxy => False_ind (x = y) (neqxy u)
    end in
  let nu_constant :=
    fun (y : A) (u v : x = y) =>
    let o := eq_dec y in
    match
      o as o0
      return
        (match o0 with
         | or_introl eqxy => eqxy
         | or_intror neqxy => False_ind (x = y) (neqxy u)
         end =
         match o0 with
         | or_introl eqxy => eqxy
         | or_intror neqxy => False_ind (x = y) (neqxy v)
         end)
    with
    | or_introl Heq => eq_refl
    | or_intror Hneq =>
        match
          Hneq u as f
          return (False_ind (x = y) f = False_ind (x = y) (Hneq v))
        with
        end
    end in
  let nu_inv := fun (y : A) (v : x = y) => comp x x y (nu x eq_refl) v in
  let trans_sym_eq :=
    fun (x y : A) (u : x = y) =>
    match u as e in (_ = y0) return (comp x y0 y0 e e = eq_refl) with
    | eq_refl => eq_refl
    end in
  let nu_left_inv_on :=
    fun (y : A) (u : x = y) =>
    match u as e in (_ = y0) return (nu_inv y0 (nu y0 e) = e) with
    | eq_refl => trans_sym_eq _ _ (nu _ eq_refl)
    end in
  fun (y : A) (p1 p2 : x = y) =>
  eq_ind (nu_inv y (nu y p1)) (fun p3 : x = y => p3 = p2)
    (eq_ind (nu_inv y (nu y p2)) (fun p3 : x = y => nu_inv y (nu y p1) = p3)
       (eq_ind (nu y p1) (fun e : x = y => nu_inv y (nu y p1) = nu_inv y e)
          eq_refl (nu y p2) (nu_constant y p1 p2))
       p2 (nu_left_inv_on _ p2))
    p1 (nu_left_inv_on _ p1).

Definition uip_trans (dec : forall x y : A, {x = y} + {x <> y}) :=
  @uip_prop_trans
    (fun a b =>
     match dec a b with
     | left pf => or_introl pf
     | right pf' => or_intror pf'
     end).

Arguments uip_prop_trans dec {x y} pf pf'.

Arguments uip_trans dec {x y} pf pf'.

Definition comp {x y y' : A} (eq1 : x = y) (eq2 : x = y') : y = y' :=
  eq_ind x (fun a : A => a = y') eq2 y eq1.

Lemma comp_self_eq_refl :
  forall (x y : A) (p : x = y), comp p p = eq_refl.
Proof.
  intros x y p.
  destruct p.
  reflexivity.
Qed.

Section OrDecFacts.

Variable dec : forall x y : A, x = y \/ x <> y.

Definition nu (x y : A) (u : x = y) : x = y :=
  match dec x y with
  | or_introl eqxy => eqxy
  | or_intror neqxy => False_ind (x = y) (neqxy u)
  end.

Definition nu_inv (x y : A) (v : x = y) : x = y :=
  comp (nu x x eq_refl) v.

Lemma nu_constant :
  forall (x y : A) (u v : x = y), nu x y u = nu x y v.
Proof.
  intros x y u v.
  unfold nu.
  destruct (dec x y) as [Heq | Hneq].
  - reflexivity.
  - elim (Hneq u).
Qed.

Lemma nu_inv_refl :
  forall x : A, nu_inv x x (nu x x eq_refl) = eq_refl.
Proof.
  intro x.
  unfold nu_inv.
  apply comp_self_eq_refl.
Qed.

Lemma nu_left_inv_on :
  forall (x y : A) (u : x = y), nu_inv x y (nu x y u) = u.
Proof.
  intros x y u.
  destruct u.
  apply nu_inv_refl.
Qed.

Lemma nu_equal_implies_eq :
  forall (x y : A) (u v : x = y),
    nu x y u = nu x y v -> u = v.
Proof.
  intros x y u v H.
  apply (f_equal (fun e : x = y => nu_inv x y e)) in H.
  rewrite (nu_left_inv_on x y u) in H.
  rewrite (nu_left_inv_on x y v) in H.
  exact H.
Qed.

Theorem uip_from_nu :
  forall (x y : A) (u v : x = y), u = v.
Proof.
  intros x y u v.
  apply nu_equal_implies_eq.
  apply nu_constant.
Qed.

Lemma eq_rect_eq_prop :
  forall (P : A -> Type) (x : A) (p : P x) (e : x = x),
    eq_rect x P p x e = p.
Proof.
  intros P x p e.
  rewrite (uip_from_nu x x e eq_refl).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma existT_inj_fixed_index :
  forall (B : A -> Type) (x : A) (u v : B x),
    existT B x u = existT B x v -> u = v.
Proof.
  intros B x u v H.
  (* projT2_eq gives transport along a proof of `x = x`; `eq_rect_eq_prop`
     collapses that transport to plain equality thanks to UIP/K derived
     earlier in this file. *)
  pose proof
    (projT2_eq
       (A := A) (P := B) (u := existT B x u) (v := existT B x v) H) as Hproj.
  pose proof
    (eq_rect_eq_prop (fun a : A => B a) x u (projT1_eq H)) as Ku.
  exact (eq_trans (eq_sym Ku) Hproj).
Qed.

End OrDecFacts.
End UIP_Trans.
End CoqLoad_6cf9901da7a7.
