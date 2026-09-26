(* Source: extracted_lemmas-gpt/Huffman/Huffman_1_theories_BTree.v
   Target lemma: pairlist_map_fst_map_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b46ebebdf628.
From Coq Require Export Compare_dec.

From Coq Require Import ArithRing ListDec.

From Huffman Require Export Code ISort Weight UniqueKey BTree.

Set Implicit Arguments.

Import ListNotations.

Section NoDupHelpers.

Variable X : Type.

End NoDupHelpers.

Section PairListHelpers.

Variable X : Type.


(* Extracted target lemma. *)
Lemma pairlist_map_fst_map_false :
  forall l : list (X * list bool),
    map fst
      (map
         (fun v : X * list bool =>
            match v with
            | (a1, b1) => (a1, false :: b1)
            end) l) = map fst l.
Proof.
  induction l as [| [a c] l IH]; simpl.
  - reflexivity.
  - rewrite IH.
    reflexivity.
Qed.

End PairListHelpers.
End CoqLoad_b46ebebdf628.
