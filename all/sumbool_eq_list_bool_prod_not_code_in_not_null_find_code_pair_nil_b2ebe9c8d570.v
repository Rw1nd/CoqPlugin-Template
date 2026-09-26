(* Source: extracted_lemmas-gpt/Huffman/Huffman_3_theories_Code.v
   Target lemma: hf_find_code_in_unique_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b2ebe9c8d570.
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

Lemma hf_find_code_in_unique :
  forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
         (c : @code A) (a : A) (bits : list bool),
    In (a, bits) c ->
    (forall bits' : list bool, In (a, bits') c -> bits' = bits) ->
    @find_code A eq_dec a c = bits.
Proof.
  intros A eq_dec c.
  induction c as [| [b bits0] c IH]; intros a bits HIn Huniq.
  - contradiction.
  - simpl in HIn.
    destruct HIn as [HIn | HIn].
    + inversion HIn; subst.
      simpl.
      destruct (eq_dec a a) as [H | H].
      * reflexivity.
      * contradiction.
    + simpl.
      destruct (eq_dec a b) as [Heq | Hneq].
      * subst b.
        assert (bits0 = bits).
        { apply Huniq. simpl. left. reflexivity. }
        subst bits0.
        reflexivity.
      * apply IH.
        -- exact HIn.
        -- intros bits' HIn'.
           apply Huniq.
           simpl.
           right.
           exact HIn'.
Qed.


(* Extracted target lemma. *)
Lemma hf_find_code_in_unique_nonempty :
  forall (A : Type) (eq_dec : forall x y : A, {x = y} + {x <> y})
         (c : @code A) (a : A) (bits : list bool),
    In (a, bits) c ->
    (forall bits' : list bool, In (a, bits') c -> bits' = bits) ->
    @not_null A c ->
    @find_code A eq_dec a c <> [].
Proof.
  intros A eq_dec c a bits HIn Huniq Hnn.
  rewrite (@hf_find_code_in_unique A eq_dec c a bits HIn Huniq).
  intro Heq.
  subst bits.
  apply (Hnn a).
  exact HIn.
Qed.

End CoqLoad_b2ebe9c8d570.
