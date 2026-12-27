import Game.Topics.ChoiceAxiom

open Set

World "ChoiceAxiom"
Level 32
Title "最小元の存在から選択関数を作る"

Introduction "
第30問の選択条件だけで、選択関数の存在を示せますか。第31問の反対称性が今回の仮定に含まれているかにも注目しましょう。
"

/-- 最小元の存在から選択関数を作る。 -/
Statement {ι α : Type*} (r : α → α → Prop) (hw : TextII.HasLeastMembers r) (A : ι → Set α) (hA : ∀ i, (A i).Nonempty) : ∃ c : ι → α, TextII.IsChoiceFunction A c := by
  Hint "第29問で定めた関数に、最小元の存在条件と各集合の非空性を渡します。"
  Hint (hidden := true) "入力例　`refine ⟨TextII.leastChoice {r} {hw} {A} {hA}, ?_⟩`"
  refine ⟨TextII.leastChoice r hw A hA, ?_⟩
  Hint "第30問で確認した選択条件をそのまま使えます。"
  Hint (hidden := true) "入力例　`exact TextII.leastChoiceValid {r} {hw} {A} {hA}`"
  exact TextII.leastChoiceValid r hw A hA

NewTheorem TextII.choiceFromLeast
DisabledTheorem TextII.choiceFromLeast

Conclusion "
### 紙の証明
各 `A i` に最小元が存在するので、第29問の定義でその一つを取ります。第30問によって得られた関数は各集合から値を選んでいます。今回は反対称性を仮定していないので、値が一意に定まるとは限りません。この Lean の証明には `Classical.choose` が入っています。

### 紙で考える課題
`r` が整列順序なら、第31問を使って各添字で選ぶ値が一意だと示せます。そのとき ZF では、どんな条件で関数のグラフを作れますか。この問の仮定と、`TextII.leastChoice` の定義で使った選択を区別して説明しましょう。
"
