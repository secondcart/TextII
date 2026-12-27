import Game.Doc.CoreObjects
import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 4
Title "添字が一つもない族の選択関数"

Introduction "
第3問では、選ぶべき集合が一つ空でした。添字の型そのものが `Empty` なら、選ぶべき場面は何回あるでしょうか。

`Empty.elim` は空の型から任意の型への関数です。
"

/-- 添字が一つもない族の選択関数。 -/
Statement {α : Type*} (A : Empty → Set α) : ∃ c : Empty → α, TextII.IsChoiceFunction A c := by
  Hint "入力が `Empty` 型で出力が任意の型となる関数を、そのまま証人にできます。"
  Hint (hidden := true) "入力例　`refine ⟨Empty.elim, ?_⟩`"
  refine ⟨Empty.elim, ?_⟩
  Hint "選択条件を調べるために、添字を受け取ってみましょう。"
  Hint (hidden := true) "入力例　`intro i`"
  intro i
  Hint "`{i}` が空の型の元になっています。ここでも `Empty.elim` が使えます。"
  Hint (hidden := true) "入力例　`exact Empty.elim {i}`"
  exact Empty.elim i

NewDefinition Empty Empty.elim
NewTheorem TextII.emptyFamilyChoice
DisabledTheorem TextII.emptyFamilyChoice

Conclusion "
### 証明を振り返る
空の族では、一つも値を指定せずに空の関数が作れます。所属を確かめる添字もないので、選択条件が破れることはありません。これは `α` が空でも同じです。
"
