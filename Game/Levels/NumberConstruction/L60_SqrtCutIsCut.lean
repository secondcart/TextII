import Game.Topics.NumberConstruction

open Set

World "NumberConstruction"
Level 60
Title "√2 に対応する Dedekind 切断"

Introduction "
第49問の有理数の切断では境界 r を指定しました。今回は境界の値を先に用意せず、四つの条件をそろえられたでしょうか。
"

/-- √2 に対応する Dedekind 切断。 -/
Statement : TextII.IsCut TextII.sqrtCut := by
  Hint "`TextII.IsCut` を四つの目標に分け、順番を確認します。"
  Hint (hidden := true) "入力例　`refine ⟨?_, ?_, ?_, ?_⟩`"
  refine ⟨?_, ?_, ?_, ?_⟩
  Hint "中の元の存在は第52問で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.sqrtCutNonempty`"
  exact TextII.sqrtCutNonempty
  Hint "外の元の存在は第53問で示しました。"
  Hint (hidden := true) "入力例　`exact TextII.sqrtCutProper`"
  exact TextII.sqrtCutProper
  Hint "下方閉性は第54問の結果です。"
  Hint (hidden := true) "入力例　`exact TextII.sqrtCutDownward`"
  exact TextII.sqrtCutDownward
  Hint "どの元からもさらに大きい元へ進めることは第59問にあります。"
  Hint (hidden := true) "入力例　`exact TextII.sqrtCutLarger`"
  exact TextII.sqrtCutLarger

NewTheorem TextII.sqrtCutLarger

Conclusion "
### 紙の証明
0 は集合に入り、2 は入りません。第54問から下方閉性が、第59問から各元より大きい元の存在が分かります。したがって有理数の符号と平方だけで定めたこの集合は Dedekind 切断です。
"
