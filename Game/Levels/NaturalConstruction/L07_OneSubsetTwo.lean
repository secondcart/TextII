import Game.Topics.NaturalConstruction

open Set

World "NaturalConstruction"
Level 7
Title "1 は2の部分集合"

Introduction "
空集合を 0 とし、集合 n に n 自身を新しい元として加えたものを後者 s(n) とします。所属と包含では、証明する条件がどう変わるでしょうか。

ここで示すのは `TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s)` です。
"

/-- 1 は2の部分集合。 -/
Statement {U : Type*} (E : U → U → Prop) (z : U) (s : U → U) (hs : TextII.SuccMapSpec E s) : TextII.ObjectSubset E (TextII.oneOf z s) (TextII.twoOf z s) := by
  Hint (strict := true) "1 の任意の元を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x hx`"
  intro x hx
  Hint (strict := true) "1 の元は1の後者にも属します。"
  Hint (hidden := true) (strict := true) "入力例　`exact TextII.memSuccOfMem {E} {s} {hs} (TextII.oneOf {z} {s}) {x} {hx}`"
  exact TextII.memSuccOfMem E s hs (TextII.oneOf z s) x hx

NewTheorem TextII.oneMemTwo

Conclusion "
### 紙の証明
1 の任意の元を取ると、それは 0 である。0 は 2 の元でもあるから、1 のどの元も 2 に属する。これが 1 が 2 の部分集合であることの意味である。
"
