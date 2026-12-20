import Game.Topics.Maps

-- 通常のLeanで実行する補足。型の違い・定義上の等号・写像の値の計算。
#check TextII.squareMap
#check TextII.squareToNonneg
#check TextII.restrictTo
#check TextII.shiftedRestricted
#eval TextII.alternating 0
#eval TextII.alternating 1
#eval TextII.alternating 2
#eval TextII.triple 1

example {α β γ δ : Type*} (f : α → β) (g : β → γ) (h : γ → δ) :
    h ∘ (g ∘ f) = (h ∘ g) ∘ f := by
  rfl

example {α β : Type*} (f : α → β) : id ∘ f = f := by
  rfl

example {α β : Type*} (f : α → β) : f ∘ id = f := by
  rfl

example : Set.range TextII.shiftedSquare = Set.range TextII.shiftedRestricted := by
  rw [TextII.shiftedRange, TextII.shiftedRestrictedRange]

/-! ## 紙の課題を Lean で確かめる -/

-- 第7問。二つの値を組にすれば、表の一行が決まります。
example (f g : Fin 2 → Fin 2) (h : (f 0, f 1) = (g 0, g 1)) : f = g := by
  funext i
  have hi : ∀ j : Fin 2, j = 0 ∨ j = 1 := by decide
  rcases hi i with hi0 | hi1
  · rw [hi0]
    exact congrArg Prod.fst h
  · rw [hi1]
    exact congrArg Prod.snd h

-- 両端の行は定値写像です。どちらも単射性・全射性を満たしません。
example : ∀ c : Fin 2, ¬ Function.Injective (fun _ : Fin 2 => c) ∧
    ¬ Function.Surjective (fun _ : Fin 2 => c) := by
  unfold Function.Injective Function.Surjective
  decide

-- 中央の二行は恒等写像と、0 と 1 を入れ替える写像です。
example : Function.Bijective (id : Fin 2 → Fin 2) ∧
    Function.Bijective (fun i : Fin 2 => 1 - i) := by
  unfold Function.Bijective Function.Injective Function.Surjective
  decide

-- 第13問。終域が実数全体だと −1 は像の外にあります。
example : (-1 : ℝ) ∉ Set.range TextII.squareMap := by
  rw [TextII.squareRange, Set.mem_Ici]
  norm_num

-- 終域を非負実数にすると、そのすべての元が像に入ります。
example : Set.range TextII.squareToNonneg = (Set.univ : Set TextII.NonnegReal) := by
  ext y
  constructor
  · intro _
    exact Set.mem_univ y
  · intro _
    refine ⟨Real.sqrt y.val, ?_⟩
    apply Subtype.ext
    exact Real.sq_sqrt y.property

-- 第24問。二つの合成の値を表と同じ順に並べます。
private noncomputable def outputs (x : ℝ) : ℝ × ℝ :=
  ((TextII.squareMap ∘ TextII.addOne) x, (TextII.addOne ∘ TextII.squareMap) x)

example : outputs 0 = (1, 1) ∧ outputs 1 = (4, 2) ∧ outputs (-1) = (0, 2) := by
  norm_num [outputs, TextII.squareMap, TextII.addOne, Function.comp_apply]

-- 第31問。拡張後の定義域に属することも反例の一部です。
example : ∃ a ∈ Set.Ici (-1 : ℝ), ∃ b ∈ Set.Ici (-1 : ℝ),
    a ≠ b ∧ TextII.shiftedSquare a = TextII.shiftedSquare b := by
  refine ⟨-1, ?_, 1, ?_, ?_, ?_⟩
  all_goals norm_num [Set.mem_Ici, TextII.shiftedSquare]
