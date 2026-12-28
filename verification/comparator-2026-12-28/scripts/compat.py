import sys
p=sys.argv[1]; s=open(p).read()
old="    kernelEnv \u2190 kernelEnv.replay kernelConstMap\n"
new="    -- compat: Lean 4.33 has no `Kernel.Environment.replay`; use `Environment.replay` as comparator v4.33.0 does\n    kernelEnv := (\u2190 env.replay kernelConstMap).toKernelEnv\n"
assert s.count(old)==1
open(p,"w").write(s.replace(old,new))
