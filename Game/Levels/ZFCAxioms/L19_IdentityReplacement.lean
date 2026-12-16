import Game.Topics.ZFCAxioms

open Set

World "ZFCAxioms"
Level 19
Title "置換公理図式：恒等対応の値全体"

Introduction "
置換は入力ごとに一意な出力を集める原理です。異なる入力が同じ出力を取っても構いません。恒等対応は置換の仮定の使い方を学ぶための例です。
"

/-- 置換公理図式：恒等対応の値全体。 -/
Statement {U : Type*} (E : U → U → Prop) (hRep : TextII.ReplacementFor E (fun x y => y = x)) (A : U) : ∃ B : U, ∀ y : U, E y B ↔ E y A := by
  Hint (strict := true) "各入力の値が一意に存在することを準備します。"
  Hint (hidden := true) (strict := true) "入力例　`have h : ∀ x : {U}, {E} x {A} → ∃! y : {U}, y = x := TextII.identityUniqueOn {E} {A}`"
  have h : ∀ x : U, E x A → ∃! y : U, y = x := TextII.identityUniqueOn E A
  Hint (strict := true) "置換の仮定から値全体 B を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {hRep} {A} {h} with ⟨B, hB⟩`"
  rcases hRep A h with ⟨B, hB⟩
  Hint (strict := true) "{B} を証人とします。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{B}, ?_⟩`"
  refine ⟨B, ?_⟩
  Hint (strict := true) "任意の対象 y を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro y`"
  intro y
  Hint (strict := true) "同値を二方向に分けます。最初は `{E} {y} {B} → {E} {y} {A}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "{B} に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "{A} に属する入力 x と対応条件を取り出します。"
  Hint (hidden := true) (strict := true) "入力例　`rcases ({hB} {y}).mp {hy} with ⟨x, hx, hyx⟩`"
  rcases (hB y).mp hy with ⟨x, hx, hyx⟩
  Hint (strict := true) "{y} を {x} に書き換えます。"
  Hint (hidden := true) (strict := true) "入力例　`rw [{hyx}]`"
  rw [hyx]
  Hint (strict := true) "{x} の {A} への所属を使います。"
  Hint (hidden := true) (strict := true) "入力例　`exact {hx}`"
  exact hx
  Hint (strict := true) "逆方向では {A} に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hy`"
  intro hy
  Hint (strict := true) "入力 {y} 自身を証人として {B} への所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hB} {y}).mpr ⟨{y}, {hy}, rfl⟩`"
  exact (hB y).mpr ⟨y, hy, rfl⟩

NewDefinition TextII.ReplacementFor
NewTheorem TextII.identityUniqueOn

Conclusion "
### 証明を振り返る
A の各元を自分自身に対応させると、出力全体の所属条件は A への所属と同値です。置換が保証する集合の中身を具体的に読めました。
"
