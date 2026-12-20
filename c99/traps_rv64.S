/* SPDX-License-Identifier: AGPL-3.0-only
 * HS leaf handler. sscratch points to four private, aligned doublewords.
 * The saved sepc is the resume PC. Return without advancing it.
 * Aul4.Kernel.TrapAsm checks the RV64I+Zicsr instruction words.
 */
.text
.option norvc
.p2align 2
.globl traps_rv64
.type traps_rv64, @function
traps_rv64:
    csrrw sp, sscratch, sp
    sd    t0, 0(sp)
    csrrw t0, sepc, zero
    sd    t0, 8(sp)
    csrr  t0, scause
    sd    t0, 16(sp)
    csrr  t0, htval
    sd    t0, 24(sp)
    ld    t0, 8(sp)
    csrw  sepc, t0
    ld    t0, 0(sp)
    csrrw sp, sscratch, sp
    sret
.size traps_rv64, .-traps_rv64
