import Game.Topics.Relations

World "Relations"
Level 17
Title "整数の整除関係：不成立"

Introduction "6 が 2 を割り切ると仮定し、整数 k が存在することに矛盾を導きます。"

/-- 整数の整除関係：不成立。表示された命題を証明してください。 -/
Statement : ¬ TextII.dvdRel 6 2 := by
  Hint "6 が 2 を割り切ると仮定します。"
  intro h
  Hint "2 = 6*k を満たす整数 k を取り出します。"
  rcases h with ⟨k, hk⟩
  Hint "定数倍を含む整数の等式に矛盾があるので omega を使います。"
  omega


Conclusion "omega は整数の線形算術に使えます。変数どうしの積を一般に解くものではありません。"
