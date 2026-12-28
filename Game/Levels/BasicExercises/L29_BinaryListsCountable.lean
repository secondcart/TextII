import Game.Topics.BasicExercises

open Set

World "BasicExercises"
Level 29
Title "符号化を使って有限ビット列を数える"

Introduction "
第22問では長さで列を分類しました。第28問の符号化を使えば、長さを別に記録せずに可算性を示せるでしょうか。Lean では単射性から可算性までを示し、全射性は紙の課題で調べます。
"

/-- 符号化を使って有限ビット列を数える。 -/
Statement : Countable (List Bool) := by
  Hint "自然数への単射に `.countable` を使うと、どの型の可算性が得られますか。"
  Hint (hidden := true) "入力例　`exact TextII.binaryCodeInj.countable`"
  exact TextII.binaryCodeInj.countable

NewTheorem TextII.binaryCodeInj

Conclusion "
### 紙の証明
`TextII.binaryCode` は有限ビット列から自然数への単射です。したがって有限ビット列全体は可算です。ここまでの結論には、すべての自然数が符号として現れることを示す必要はありません。

### 紙で考える課題
`TextII.binaryCode` の符号が `0` から `6` までの列を、符号から逆算して表にしてください。正の符号の偶奇から先頭と残りの符号を求めると、どの自然数から始めても空列にたどり着くのはなぜでしょうか。この方法で全射性を示し、第28問の結果と合わせてください。
"
