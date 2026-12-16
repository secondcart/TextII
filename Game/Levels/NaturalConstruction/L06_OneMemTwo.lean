import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 6
Title "1 は2の元"

Introduction "
空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

ここで示すのは `E (TextII.oneOf z s) (TextII.twoOf z s)` です。
"

/-- 1 は2の元。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint (strict := true) "集合自身はその後者に属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.selfMemSucc {E} {s} {hs} (TextII.oneOf {z} {s})`"
  exact TextII.selfMemSucc E s hs (TextII.oneOf z s)

NewTheorem TextII.memThree

Conclusion "
### 紙の証明
2 は 1 の後者である。後者を作るときにはもとの集合を一つの元として加えるので、1 は必ず 2 に属する。ここでは 1 そのものの所属を調べた。
"
