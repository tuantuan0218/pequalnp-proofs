
---

## 附录：收紧界计算实证（2026-12-24, 协调者离线验证）
- 脚本: pequalnp-proofs 仓外 J:\p=np\dl\check_xor_fold_tight.py（结果 docs/xorfold_tight_check.txt）
- 方法: L=2..32 各 200 组随机 size(1..50)，逐轮 pairStepNat 折叠至单元素
- 结果: final ≤ (S0+5L)·2^⌈log2 L⌉ 零违例（broken_cases=0），支持正文「2^(L+2) 可收紧至 2^(⌈log2 L⌉+2)」猜想
- 性质: 计算证据，非证明；Lean 形式化仍待 lake 环境
