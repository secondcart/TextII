import Game.Topics.EquivalenceRelations

World "EquivalenceRelations"
Level 3
Title "3を法とする合同：不成立"

Introduction "
今度は 1 と 2 を比べます。合同であるという仮定から「ある整数が存在する」と言えたら、その整数が満たす等式を調べましょう。
"

/-- 3を法とする合同：不成立。 -/
Statement : ¬ TextII.modRel 3 1 2 := by
  Hint (strict := true) "1 と 2 が合同と仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "1-2=3*k を満たす整数を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "このような整数 {k} は存在しません。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 紙の証明
合同なら整数 k があって −1 = 3k です。ところが 3k は 3 で割り切れ、−1 は割り切れません。この矛盾により 1 と 2 は 3 を法として合同ではありません。
"
