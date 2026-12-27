import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 30
Title "最小元の所属から選択条件を得る"

Introduction "
第29問で得た所属と最小性のうち、第1問の選択関数の条件に必要なのはどちらでしょうか。
"

/-- 最小元の所属から選択条件を得る。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : TextII.IsChoiceFunction A (TextII.leastChoice r hw A hA) := by
  Hint "選択条件を一つの添字について示しましょう。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "第29問の `TextII.leastChoiceSpec` で得た連言から、所属の方を取り出してください。"
  Hint (hidden := true) "入力例　`exact (TextII.leastChoiceSpec {r} {hw} {A} {hA} {i}).1`"
  exact (TextII.leastChoiceSpec r hw A hA i).1

NewTheorem TextII.leastChoiceValid
DisabledTheorem TextII.leastChoiceValid

Conclusion "
### 紙の証明
任意の添字 `i` を取ります。第29問の連言の第一成分から、選んだ最小元が `A i` に入ると分かります。これがすべての添字で成り立つので、選択関数です。
"
