import Game.Topics.Relations

World "Relations"
Level 17
Title "整数の整除関係：不成立"

Introduction "
6 が 2 を割り切ると仮定し、整数 k が存在することに矛盾を導きます。

否定の中身を仮定したとき、どの事実と両立しなくなるかを探してください。
"

/-- 整数の整除関係：不成立。 -/
Statement : ¬ TextII.dvdRel 6 2 := by
  Hint (strict := true) "6 が 2 を割り切ると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro h`"
  intro h
  Hint (strict := true) "2 = 6*k を満たす整数 k を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} with ⟨k, hk⟩`"
  rcases h with ⟨k, hk⟩
  Hint (strict := true) "定数倍を含む整数の等式に矛盾があるので omega を使います。"
  Hint (hidden := true) (strict := true) "入力例　`omega`"
  omega

Conclusion "
### 証明を振り返る
2 = 6k を満たす整数 k は存在しません。k が正なら右辺は 6 以上、0 以下なら右辺も 0 以下だからです。
"
