import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 19
Title "追加仮定の下で自己所属と否定が同値になる"

Introduction "
R が A に属するという追加仮定 hRA を用いて、自己所属とその否定の同値を証明します。逆方向で hRA が必要になることを確認しましょう。
"

/-- 追加仮定の下で自己所属と否定が同値になる。 -/
Statement {U : Type*} (E : U → U → Prop) (A R : U) (hR : TextII.BoundedRussellSpec E A R) (hRA : E R A) : E R R ↔ ¬ E R R := by
  Hint (strict := true) "同値を二方向に分けます。最初は `{E} {R} {R} → ¬{E} {R} {R}` です。"
  Hint (hidden := true) (strict := true) "入力例　`constructor`"
  constructor
  Hint (strict := true) "まず {R} が自身に属すると仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hRR`"
  intro hRR
  Hint (strict := true) "所属条件から連言を取り出します。途中で使う `{E} {R} {A} ∧ ¬{E} {R} {R}` を先に示しましょう。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {A} ∧ ¬ {E} {R} {R} := ({hR} {R}).mp {hRR}`"
  have h : E R A ∧ ¬ E R R := (hR R).mp hRR
  Hint (strict := true) "第二成分が自己所属の否定です。"
  Hint (hidden := true) (strict := true) "入力例　`exact {h}.2`"
  exact h.2
  Hint (strict := true) "逆方向では自己所属しないと仮定します。"
  Hint (hidden := true) (strict := true) "入力例　`intro hnRR`"
  intro hnRR
  Hint (strict := true) "ここで追加仮定 {hRA} が必要になります。"
  Hint (hidden := true) (strict := true) "入力例　`have h : {E} {R} {A} ∧ ¬ {E} {R} {R} := ⟨{hRA}, {hnRR}⟩`"
  have h : E R A ∧ ¬ E R R := ⟨hRA, hnRR⟩
  Hint (strict := true) "限定された所属条件の逆方向で {R} の自己所属を得ます。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hR} {R}).mpr {h}`"
  exact (hR R).mpr h

Conclusion "
### 証明を振り返る
さらに R ∈ A を仮定すると、条件の前半が満たされて自己所属とその否定が同値になります。矛盾を生むのはこの追加仮定です。
"
