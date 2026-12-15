import Game.Topics.StructureIsomorphisms

open Set

World "StructureIsomorphisms"
Level 22
Title "例27.1：2倍する写像は加法を保つ"

Introduction "偶数の加法は閉性を証明した後、instance : Add EvenInt で定義しました。Add だけでは結合性などは仮定されません。"

/-- 例27.1：2倍する写像は加法を保つ。 -/
Statement : TextII.PreservesAdd TextII.evenDouble := by
  Hint "任意の整数二つを取ります。"
  intro m n
  Hint "偶数の部分型の等号を値の等号に帰着させます。"
  apply Subtype.ext
  Hint "加法と2倍の定義を展開します。"
  change 2 * (m + n) = 2 * m + 2 * n
  Hint "分配法則により成立します。"
  ring

NewTheorem TextII.evenDoubleBijective

Conclusion "この問題をクリアしました。次の問題へ進みましょう。"
