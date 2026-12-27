import Game.Doc.CoreObjects
import Game.Doc.Support
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 10
Title "有限選択で先頭と残りをつなぐ"

Introduction "
先頭で選ぶ値 `x` と、残りの選択関数 `c` が用意できたら、一本の関数にまとめても、各位置でその集合の元を選べているでしょうか。

`Fin.cases x c` は、`0` に `x`、`j.succ` に `c j` を返します。証明で使う `motive` には、添字 `k` ごとに示したい所属条件を書きます。
"

/-- 有限選択で先頭と残りをつなぐ。 -/
Statement {α : Type*} (n : ℕ) (A : Fin (n + 1) → Set α) (x : α) (c : Fin n → α) (hx : x ∈ A 0) (hc : TextII.IsChoiceFunction (fun i => A i.succ) c) : TextII.IsChoiceFunction A (Fin.cases x c) := by
  Hint "関数の値を確認したい添字を受け取ります。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "`Fin.cases` の `motive` に、組み合わせた関数の値が同じ添字の集合に入るという命題を渡します。"
  Hint (hidden := true) "入力例　`refine Fin.cases (motive := fun k => Fin.cases {x} {c} k ∈ {A} k) ?_ ?_ {i}`"
  refine Fin.cases (motive := fun k => Fin.cases x c k ∈ A k) ?_ ?_ i
  Hint "先頭での値には `Fin.cases_zero` を使えます。"
  Hint (hidden := true) "入力例　`rw [Fin.cases_zero]`"
  rw [Fin.cases_zero]
  Hint "先頭で選んだ値の所属を保証する仮定はどれですか。"
  Hint (hidden := true) "入力例　`exact {hx}`"
  exact hx
  Hint "後続の枝では、残りの族の添字を一つ受け取ります。"
  Hint (hidden := true) "入力例　`intro j`"
  intro j
  Hint "`Fin.cases_succ` で、後続の位置を残りの関数の値に直します。"
  Hint (hidden := true) "入力例　`rw [Fin.cases_succ]`"
  rw [Fin.cases_succ]
  Hint "残りの族についての仮定 `{hc}` を、その添字で使います。"
  Hint (hidden := true) "入力例　`exact {hc} {j}`"
  exact hc j

NewDefinition Fin.cases
NewTheorem Fin.cases_zero Fin.cases_succ TextII.choiceConsValid
DisabledTheorem TextII.choiceConsValid

Conclusion "
### 証明を振り返る
`Fin (n + 1)` の添字は先頭と後続に分かれます。先頭では `hx`、後続では `hc j` を使いました。`c j` の所属先が `A j.succ` になるのは、先頭の分だけ添字がずれるためです。
"
