(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_decode_aux_restart
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b3570d875c78.
From Coq Require Bool.

From Coq Require Import Sorting.Permutation.

From Huffman Require Export AuxLib UniqueKey Frequency.

From Coq Require Import Lists.List.

Import ListNotations.

Inductive is_prefix : list bool -> list bool -> Prop :=
  | is_prefix_nil : forall l, is_prefix [] l
  | is_prefix_cons : forall b l1 l2,
      is_prefix l1 l2 -> is_prefix (b :: l1) (b :: l2).

Definition code (A : Type) : Type := list (A * list bool).

Fixpoint find_val (A : Type) (bits : list bool) (c : code A) : option A :=
  match c with
  | [] => None
  | (a, bits') :: c' =>
      match list_eq_dec Bool.bool_dec bits bits' with
      | left _ => Some a
      | right _ => find_val A bits c'
      end
  end.

Definition unique_prefix (A : Type) (c : code A) : Prop :=
  (forall (a1 a2 : A) (bits1 bits2 : list bool),
      In (a1, bits1) c -> In (a2, bits2) c ->
      is_prefix bits1 bits2 -> a1 = a2) /\
  unique_key c.

Definition not_null (A : Type) (c : code A) : Prop :=
  forall a : A, ~ In (a, []) c.

Lemma hf_find_val_notin_none :
  forall (A : Type) (bits : list bool) (c : @code A),
    (forall a : A, ~ In (a, bits) c) ->
    @find_val A bits c = None.
Proof.
  intros A bits c Hnot.
  induction c as [| [a0 bits0] c IH].
  - reflexivity.
  - simpl.
    destruct (list_eq_dec Bool.bool_dec bits bits0) as [Heq | Hneq].
    + subst bits0.
      exfalso.
      apply (Hnot a0).
      simpl.
      left.
      reflexivity.
    + apply IH.
      intros a HIn.
      apply (Hnot a).
      simpl.
      right.
      exact HIn.
Qed.

Lemma hf_not_null_find_val_nil :
  forall (A : Type) (c : @code A),
    @not_null A c ->
    @find_val A [] c = None.
Proof.
  intros A c Hnn.
  apply (@hf_find_val_notin_none A [] c).
  intro a.
  apply Hnn.
Qed.

Fixpoint find_code (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
         (a : A) (c : code A) : list bool :=
  match c with
  | [] => []
  | (b, bits) :: c' =>
      match eq_dec a b with
      | left _ => bits
      | right _ => find_code A eq_dec a c'
      end
  end.

Fixpoint encode (A : Type)
         (eq_dec : forall x y : A, {x = y} + {x <> y})
         (c : code A) (m : list A) : list bool :=
  match m with
  | [] => []
  | a :: m' => find_code A eq_dec a c ++ encode A eq_dec c m'
  end.

Definition in_alphabet (A : Type) (m : list A) (c : code A) : Prop :=
  forall a : A, In a m -> exists bits : list bool, In (a, bits) c.

Fixpoint decode_aux (A : Type) (c : code A) (head : list bool) (m : list bool) :
  list A :=
  match m with
  | [] =>
      match find_val A head c with
      | Some a => [a]
      | None => []
      end
  | b :: m' =>
      match find_val A head c with
      | Some a => a :: decode_aux A c [b] m'
      | None => decode_aux A c (head ++ [b]) m'
      end
  end.

Definition decode (A : Type) (c : code A) (m : list bool) : list A :=
  decode_aux A c [] m.


(* Extracted target lemma. *)
Lemma hf_decode_aux_restart :
  forall (A : Type) (c : @code A) (b : bool) (m : list bool),
    @not_null A c ->
    @decode_aux A c [] (b :: m) = @decode_aux A c [b] m.
Proof.
  intros A c b m Hnn.
  simpl.
  rewrite (@hf_not_null_find_val_nil A c Hnn).
  reflexivity.
Qed.

End CoqLoad_b3570d875c78.
