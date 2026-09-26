(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_66_theories_Data_Eq_UIP_trans.v
   Target lemma: transport_preserves_given_value_sum
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_68a3285b16e3.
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

Section OrDecFacts.

Variable dec : forall x y : A, x = y \/ x <> y.

Definition nu (x y : A) (u : x = y) : x = y :=
  match dec x y with
  | or_introl eqxy => eqxy
  | or_intror neqxy => False_ind (x = y) (neqxy u)
  end.

Definition nu_inv (x y : A) (v : x = y) : x = y :=
  comp (nu x x eq_refl) v.

End OrDecFacts.

Section SumDecFacts.

Variable dec : forall x y : A, {x = y} + {x <> y}.

Definition dec_or_of_sumbool (x y : A) : x = y \/ x <> y :=
  match dec x y with
  | left pf => or_introl pf
  | right pf => or_intror pf
  end.

Theorem uip_trans_correct :
  forall (x y : A) (pf pf' : x = y), pf = pf'.
Proof.
  intros x y pf pf'.
  exact (uip_trans dec pf pf').
Qed.

Lemma eq_rect_proof_irrelevance_sum :
  forall (P : A -> Type) (x y : A) (p : P x) (e1 e2 : x = y),
    eq_rect x P p y e1 = eq_rect x P p y e2.
Proof.
  intros P x y p e1 e2.
  rewrite (uip_trans_correct x y e1 e2).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma transport_preserves_given_value_sum :
  forall (B : A -> Type) (x y : A) (u : B x) (v : B y) (e1 e2 : x = y),
    eq_rect x B u y e1 = v ->
    eq_rect x B u y e2 = v.
Proof.
  intros B x y u v e1 e2 H.
  rewrite <- (eq_rect_proof_irrelevance_sum B x y u e1 e2).
  exact H.
Qed.

End SumDecFacts.
End UIP_Trans.
End CoqLoad_68a3285b16e3.
