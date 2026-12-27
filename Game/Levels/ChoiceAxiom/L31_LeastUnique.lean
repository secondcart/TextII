import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 31
Title "反対称性から最小元の一意性を示す"

Introduction "
同じ集合で `a` と `b` がどちらも最小だとします。第29問で仮定しなかった反対称性を加えると、二つの値の一致をどう導けますか。
"

/-- 反対称性から最小元の一意性を示す。 -/
Statement {α : Type*} (r : α → α → Prop) (hanti : TextII.RelAntisymm r) (S : Set α) (a b : α) (ha : a ∈ S) (hb : b ∈ S) (hminA : ∀ x ∈ S, r a x) (hminB : ∀ x ∈ S, r b x) : a = b := by
  Hint (strict := true) "最初の候補の最小性を、もう一方の候補とその所属に適用します。"
  Hint (hidden := true) (strict := true) "入力例　`have hab : {r} {a} {b} := {hminA} {b} {hb}`"
  have hab : r a b := hminA b hb
  Hint (strict := true) "今度は `{hminB}` で逆向きの比較を作ります。"
  Hint (hidden := true) (strict := true) "入力例　`have hba : {r} {b} {a} := {hminB} {a} {ha}`"
  have hba : r b a := hminB a ha
  Hint "得られた二方向の比較を `{hanti}` に渡しましょう。"
  Hint (hidden := true) "入力例　`exact {hanti} {a} {b} {hab} {hba}`"
  exact hanti a b hab hba

NewTheorem TextII.choiceLeastUnique
DisabledTheorem TextII.choiceLeastUnique

Conclusion "
### 紙の証明
`b ∈ S` なので `a` の最小性から `r a b` を得ます。同様に `a ∈ S` なので `b` の最小性から `r b a` を得ます。二方向の比較に反対称性を使うと `a = b` です。
"
