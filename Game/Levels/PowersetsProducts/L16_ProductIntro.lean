import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 16
Title "直積への所属を証明する"

Introduction "
第一成分が A に属し、第二成分が B に属するとき、順序対は直積の元です。

ここで示すのは `(a, b) ∈ A.prod B` です。
"

/-- 直積への所属を証明する。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  Hint (strict := true) "両成分の所属をそれぞれ示します。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "第一成分の所属は仮定 {ha} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {ha}`"
  exact ha
  Hint (strict := true) "第二成分の所属は仮定 {hb} です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hb}`"
  exact hb

Conclusion "
### 紙の証明
順序対 (a,b) の第一成分 a は A に入り、第二成分 b は B に入る。この二つの事実が直積の所属条件のすべてなので、両方の仮定をその順に組み合わせて証明が完成する。
"
