import Game.Topics.NaiveSetTheory

open Set

World "NaiveSetTheory"
Level 15
Title "無制限な内包を仮定すると普遍集合が得られる"

Introduction "
ここで E x y は、同じ型の二つの対象の間の「x は y の元」を表す関係です。すべての条件から自由に集合を作れるなら、「自分自身に属さない」という条件にも使えるはずです。

すべての対象が満たす条件 x = x を選びます。
"

/-- 無制限な内包を仮定すると普遍集合が得られる。 -/
Statement {U : Type*} (E : U → U → Prop) (h : TextII.Unrestricted E) : ∃ V : U, ∀ x : U, E x V := by
  Hint (strict := true) "すべての対象が満たす条件 x = x を選びます。"
  Hint (hidden := true) (strict := true) "入力例　`rcases {h} (fun x => x = x) with ⟨V, hV⟩`"
  rcases h (fun x => x = x) with ⟨V, hV⟩
  Hint (strict := true) "{V} を存在命題の証人に選びます。"
  Hint (hidden := true) (strict := true) "入力例　`refine ⟨{V}, ?_⟩`"
  refine ⟨V, ?_⟩
  Hint (strict := true) "任意の対象を取ります。"
  Hint (hidden := true) (strict := true) "入力例　`intro x`"
  intro x
  Hint (strict := true) "反射律と同値の逆方向で所属を証明します。"
  Hint (hidden := true) (strict := true) "入力例　`exact ({hV} {x}).mpr rfl`"
  exact (hV x).mpr rfl

Conclusion "
### 証明を振り返る
すべての対象で真となる条件を選ぶと、無制限な内包から全対象を元に持つ普遍集合が得られます。
"
