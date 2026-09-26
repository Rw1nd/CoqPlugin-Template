(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_60_theories_Data_Checked.v
   Target lemma: Checked_None_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5254b5e8c0c4.
Require Import Coq.Init.Datatypes.

Require Import Coq.Bool.Bool.

Require Import Coq.Init.Specif.

Require Import ExtLib.Data.Checked.

Section Checked_Properties.

Context {T : Type}.

Context {F : T -> Type}.

Arguments Checked {T} {F} o.

Definition checked_payload (o : option T) (d : Checked o)
    : match o with
      | None => unit
      | Some v => F v
      end :=
    match d in Checked o
          return match o with
                 | None => unit
                 | Some v => F v
                 end
    with
    | Success _ pf => pf
    | Failure _ => tt
    end.

Definition payload_checked (o : option T)
    : (match o with
       | None => unit
       | Some v => F v
       end) -> Checked o :=
    match o return (match o with
                    | None => unit
                    | Some v => F v
                    end) -> Checked o with
    | None => fun _ => Failure F
    | Some v => fun pf => Success F pf
    end.

Definition checked_witness {v : T} (d : @Checked T F (Some v)) : F v :=
    checked_payload (Some v) d.

Definition checked_to_sigma_option (o : option T) (d : @Checked T F o)
    : option { v : T & F v } :=
    match d with
    | Success _ pf => Some (existT F _ pf)
    | Failure _ => None
    end.

Definition sigma_option_to_checked (x : option { v : T & F v })
    : { o : option T & Checked o } :=
    match x with
    | None => existT (fun o => Checked o) None (Failure F)
    | Some s =>
      match s with
      | existT _ v pf => existT (fun o => Checked o) (Some v) (Success F pf)
      end
    end.

Lemma payload_checked_inverse1 :
    forall (o : option T) (d : Checked o),
      payload_checked o (checked_payload o d) = d.
  Proof.
    intros o d.
    destruct d.
    - reflexivity.
    - reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma Checked_None_unique :
    forall d : Checked None,
      d = Failure F.
  Proof.
    intro d.
    symmetry.
    exact (payload_checked_inverse1 None d).
  Qed.

End Checked_Properties.
End CoqLoad_5254b5e8c0c4.
