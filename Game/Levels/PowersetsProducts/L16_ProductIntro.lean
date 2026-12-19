import Game.Topics.PowersetsProducts

World "PowersetsProducts"
Level 16
Title "直積への所属を証明する"

Introduction "
第15問の直積の定義を、所属の証明を組み立てるために使います。第2回の連言の作り方と比較しましょう。
"

/-- 直積への所属を証明する。 -/
Statement {α β : Type*} (A : Set α) (B : Set β) (a : α) (b : β) (ha : a ∈ A) (hb : b ∈ B) : (a, b) ∈ Set.prod A B := by
  Hint "両成分の所属をそれぞれ示します。"
  Hint (hidden := true) "入力例　`constructor`"
  constructor
  Hint "第一成分の所属は仮定 {ha} です。"
  Hint (hidden := true) "入力例　`exact {ha}`"
  exact ha
  Hint "第二成分の所属は仮定 {hb} です。"
  Hint (hidden := true) "入力例　`exact {hb}`"
  exact hb

Conclusion "
### 紙の証明
順序対 (a,b) の第一成分 a は A に入り、第二成分 b は B に入ります。この二つの事実が直積の所属条件のすべてなので、両方の仮定をその順に組み合わせて証明が完成します。
"
