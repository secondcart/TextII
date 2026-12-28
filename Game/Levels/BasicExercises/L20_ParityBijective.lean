import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 20
Title "正の自然数とビットの組を正の自然数に対応させる"

Introduction "
番号が漏れず、しかも同じ番号が別の組に割り当てられないことを、どの二問で確認しましたか。それぞれを全単射の条件と照らし合わせましょう。
"

/-- 正の自然数とビットの組を正の自然数に対応させる。 -/
Statement : Function.Bijective TextII.parityMap := by
  Hint "`Function.Bijective` が求める順に、単射性と全射性の証明を組にします。"
  Hint (hidden := true) "入力例　`exact ⟨TextII.parityInj, TextII.paritySurj⟩`"
  exact ⟨TextII.parityInj, TextII.paritySurj⟩

NewTheorem TextII.paritySurj

Conclusion "
### 紙の証明
第16問により同じ番号を持つ二つの入力は一致し、第19問によりどの正の番号にも入力があります。したがって各番号の原像はちょうど一つで、`TextII.parityMap` は全単射です。

### 紙で考える課題
`n = 1, 2, 3, 4` について、`TextII.parityMap` の二つの出力を表にしてください。第18回第47問の `TextII.intCode` は、非負の整数 `z` に `2z + 1`、負の整数 `z` に `−2z` を割り当てます。各出力に対応する整数を表に書き足し、整数をどう二組に分けたのか説明してください。
"
