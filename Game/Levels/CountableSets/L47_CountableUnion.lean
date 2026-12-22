import Game.Topics.CountableSets

open Set

World "CountableSets"
Level 47
Title "可算個の可算集合の和"

Introduction "
行の集合も、どの行の中身も可算だとします。空の行や同じ元が複数の行に現れる場合も含め、表の全体を一つの自然数で番号付けできるでしょうか。
"

/-- 可算個の可算集合の和。 -/
Statement {α ι : Type*} [Countable ι] (A : ι → Set α) (hA : ∀ i, (A i).Countable) : (⋃ i, A i).Countable := by
  Hint "添字の型は可算です。各行についての仮定を `Set.countable_iUnion` に渡しましょう。"
  Hint (hidden := true) "入力例　`exact Set.countable_iUnion {hA}`"
  exact Set.countable_iUnion hA

NewTheorem Set.countable_iUnion

Conclusion "
### 紙の証明
可算な添字に重複のない番号を付け、各行からも自然数への単射を一つずつ選びます。ここで各行に単射が存在するという情報から一斉に番号付けをそろえるのが、可算選択を使う箇所です。行番号と行内の番号を第25問の方法で一つの番号にします。同じ元が複数の行にあるときは最小の番号を採ればよく、異なる元は同じ番号になりません。空の行に番号を付ける対象はありません。Lean では `Set.countable_iUnion` にこの議論を任せます。
"
